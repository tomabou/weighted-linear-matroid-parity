import PortChartTravel

/-! Replay exactly the consumed row/column stream, including repeated slots. Only the end sentinel is needed at entry. No success bit is trusted to represent an exchange. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotQueue (Pairs words)
variable {t : Table} {d : Bid} {L : Labels} {xs : Pairs}

namespace Replay

structure Cursor (t : Table) (u : Input F P) (L : Labels) (xs : Pairs) (x : Ctrl F P) : Prop where
  mark : x.index 10=flags t u.n
  zero : x.index 11=0
  slot : x.index 12=positions t u
  pairs : x.index 13=count u
  start : queueBase t u≤x.index 14
  stop : x.index 15=x.index 14+2*xs.length
  high : x.index 15<positions t u
  data : words (tape x) (x.index 14) xs
  tracks : Tracks t u L x

def fetchOps : List Atom := [.get 16 14,.inc 14,.get 17 14,.inc 14,.mov 18 10,.mov 19 12,.lit 20 0,.lit 21 1]
def tick := block fetchOps ;;ₚ sweep
def rolls := loop (.le 15 14) tick

structure Pulled (t : Table) (u : Input F P) (L : Labels) (a b : Nat) (x y : Ctrl F P) : Prop where
  frame : Untouched x y 14 23
  ptr : y.index 14=x.index 14+2
  endPtr : y.index 15=x.index 15
  row : y.index 16=a
  col : y.index 17=b
  head : Finger t u 0 y
  tracks : Tracks t u L y

omit [DecidableEq F] [DecidableLE P] in
theorem fetch (sc : Scalars P) (h : Cursor t u L ((a,b)::xs) x) :
    Pulled t u L a b x (after sc x fetchOps) := by
  have lo := h.start
  have m := margin t u
  have l := flagHigh t u.n
  have da : x.index (x.index 14)=a := h.data.1
  have db : x.index (x.index 14+1)=b := h.data.2.1
  have k : Untouched x (after sc x fetchOps) 14 23 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i hi
    simp only [fetchOps,after,act,key,ite_eq_right (show i≠14 by omega),ite_eq_right (show i≠16 by omega),
      ite_eq_right (show i≠17 by omega),ite_eq_right (show i≠18 by omega),ite_eq_right (show i≠19 by omega),
      ite_eq_right (show i≠20 by omega),ite_eq_right (show i≠21 by omega)]
  refine ⟨k,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,
    h.tracks.move (fun _ _=>k.same _ (by omega)) (fun _ _=>k.same _ (by omega))⟩
  · rfl
  · rfl
  · exact da
  · change (setI (setI x 16 (x.index (x.index 14))) 14 (x.index 14+1)).index (x.index 14+1)=b
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),db]
  · exact h.mark
  · exact h.slot
  · rfl
  · rfl

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Cursor.next (h : Cursor t u L ((a,b)::xs) x) (g : Pulled t u L a b x y)
    (c : Changed t u y z 18) (s : Tracks t u (switchAll L a b) z) :
    Cursor t u (switchAll L a b) xs z := by
  have frame : Changed t u x z 14 := (g.frame.changed t u).trans (c.shrink (by decide))
  have ptr : z.index 14=x.index 14+2 := (c.low (by decide) (by decide)).trans g.ptr
  have stop : z.index 15=x.index 15 := (c.low (by decide) (by decide)).trans g.endPtr
  have lo := h.start
  have hi := h.high
  have endAt := h.stop
  rw [List.length_cons] at endAt
  refine ⟨(frame.low (by decide) (by decide)).trans h.mark,
    (frame.low (by decide) (by decide)).trans h.zero,(frame.low (by decide) (by decide)).trans h.slot,
    (frame.low (by decide) (by decide)).trans h.pairs,by omega,by omega,by omega,?_,s⟩
  rw [ptr]
  exact StencilPivotQueue.copy h.data.2.2 (fun i _ _=>frame.queue (by omega) (by omega))

theorem tickRun (sc : Scalars P) (h : Cursor t u L ((a,b)::xs) x) :
    ∃ y, Runs sc u tick x y (15*count u+9) ∧ Changed t u x y 14 ∧
      Cursor t u (switchAll L a b) xs y := by
  have g := fetch sc h
  obtain ⟨y,b,c,s⟩ := sweepRun sc g.head g.tracks ((g.frame.same _ (by decide)).trans h.zero)
    ((g.frame.same _ (by decide)).trans h.pairs) g.row g.col
  exact ⟨y,((straight sc u x fetchOps).seq b).mono (by change 8+(15*count u+1)≤_;omega),
    (g.frame.changed t u).trans (c.shrink (by decide)),h.next g c s⟩

theorem rollsRun (sc : Scalars P) (h : Cursor t u L xs x) :
    ∃ y, Runs sc u rolls x y (xs.length*(15*count u+11)+1) ∧
      Changed t u x y 14 ∧ Tracks t u (travel L xs) y := by
  induction xs generalizing L x with
  | nil =>
    have stop : test x (.le 15 14) := by rw [test,h.stop,List.length_nil];omega
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨x,Runs.stop sc u stop tick,(Untouched.refl _ _ _).changed _ _,h.tracks⟩
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    have more : ¬test x (.le 15 14) := by rw [test,h.stop,List.length_cons];omega
    obtain ⟨y,g,c,k⟩ := tickRun sc h
    obtain ⟨z,l,q,r⟩ := ih k
    exact ⟨z,(Runs.again more g l).mono (by rw [List.length_cons,Nat.succ_mul xs.length];omega),
      c.trans q,r⟩

end Replay
end PortChart
