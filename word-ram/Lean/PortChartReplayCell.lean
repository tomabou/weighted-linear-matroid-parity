import PortChartRelabel

/-! Read and publish the two cells for one label, addressing the arrays by their current cursors. Apart from scratch and these cells all words are preserved. -/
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

structure Finger (t : Table) (u : Input F P) (j : Nat) (x : Ctrl F P) : Prop where
  mark : x.index 18=flags t u.n+j
  slot : x.index 19=positions t u+j
  cursor : x.index 20=j
  unit : x.index 21=1

def holds (t : Table) (u : Input F P) (j : Nat) (x : Ctrl F P) (p : Position) :=
  (x.index (flags t u.n+j)≠0 ↔ p.row=true) ∧ x.index (positions t u+j)=p.slot

structure Touched (t : Table) (u : Input F P) (j : Nat) (x y : Ctrl F P) : Prop where
  frame : Changed t u x y 18
  other : ∀ i<count u, i≠j → y.index (flags t u.n+i)=x.index (flags t u.n+i) ∧
    y.index (positions t u+i)=x.index (positions t u+i)
  next : Finger t u (j+1) y

def loadOps : List Atom := [.get 22 18,.get 23 19]
def storeOps : List Atom := [.save 18 22,.save 19 23,.inc 18,.inc 19,.inc 20]
def cell := block loadOps ;;ₚ switch ;;ₚ block storeOps

variable {p : Position}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Finger.move (f : Finger t u j x) (w : Untouched x y 22 23) : Finger t u j y := by
  exact ⟨(w.same _ (by decide)).trans f.mark,(w.same _ (by decide)).trans f.slot,
    (w.same _ (by decide)).trans f.cursor,(w.same _ (by decide)).trans f.unit⟩

omit [DecidableEq F] [DecidableLE P] in
theorem load (sc : Scalars P) (f : Finger t u j x) (h : holds t u j x p) :
    Untouched x (after sc x loadOps) 22 23 ∧ active (after sc x loadOps) p := by
  have a := margin t u
  refine ⟨⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro i hi
    simp only [loadOps,after,act,key,ite_eq_right (show i≠22 by omega),ite_eq_right (show i≠23 by omega)]
  simp only [active,loadOps,after,act,key,f.mark,f.slot,ite_eq_right (show positions t u+j≠22 by omega),
    ite_true,ite_eq_right (show (22:Nat)≠23 by decide),ite_eq_right (show (19:Nat)≠22 by decide)]
  exact h

omit [DecidableEq F] [DecidableLE P] in
theorem store (sc : Scalars P) (f : Finger t u j x) (hj : j<count u) (h : active x p) :
    Touched t u j x (after sc x storeOps) ∧ holds t u j (after sc x storeOps) p := by
  let w := setI (setI x (flags t u.n+j) (x.index 22)) (positions t u+j) (x.index 23)
  let z := after sc w [.inc 18,.inc 19,.inc 20]
  have low := flagHigh t u.n
  have m := margin t u
  have eq : queueBase t u=flags t u.n+count u := rfl
  have hi : 49<positions t u+j := by omega
  have e : after sc x storeOps=z := by
    rw [storeOps,after,act,after,act,f.mark,set_ne _ _ (show 19≠flags t u.n+j by omega),
      set_ne _ _ (show 23≠flags t u.n+j by omega),f.slot]
  rw [e]
  have fixed (i : Nat) (di : i<18 ∨ 20<i) (a : i≠flags t u.n+j) (b : i≠positions t u+j) :
      z.index i=x.index i := by
    simp only [z,w,after,act,key,ite_eq_right (show i≠18 by omega),ite_eq_right (show i≠19 by omega),
      ite_eq_right (show i≠20 by omega),ite_eq_right a,ite_eq_right b]
  have pre (i : Nat) (li : i≤23) : w.index i=x.index i := by
    rw [show w.index i=_ from set_ne _ _ (show i≠positions t u+j by omega),
      set_ne _ _ (show i≠flags t u.n+j by omega)]
  refine ⟨⟨⟨?_,rfl,rfl,rfl⟩,?_,⟨?_,?_,?_,?_⟩⟩,?_⟩
  · intro i a b c
    unfold extent at c
    exact fixed _ (by omega) (by omega) (by omega)
  · intro i hi' ne
    exact ⟨fixed _ (by omega) (by omega) (by omega),fixed _ (by omega) (by omega) (by omega)⟩
  · simp [z,after,act,setI,put,pre 18 (by decide),f.mark,Nat.add_assoc]
  · simp [z,after,act,setI,put,pre 19 (by decide),f.slot,Nat.add_assoc]
  · simp [z,after,act,setI,put,pre 20 (by decide),f.cursor]
  · exact (fixed _ (by decide) (by omega) (by omega)).trans f.unit
  · have post (i : Nat) (li : 49<i) : z.index i=w.index i := by
      simp only [z,after,act,key,ite_eq_right (show i≠18 by omega),ite_eq_right (show i≠19 by omega),
        ite_eq_right (show i≠20 by omega)]
    rw [holds,post _ (by omega),post _ (by omega),show w.index (positions t u+j)=_ from set_eq _ _ _,
      show w.index (flags t u.n+j)=_ from set_ne _ _ (show flags t u.n+j≠positions t u+j by omega),
      set_eq]
    exact h

theorem cellRun (sc : Scalars P) (f : Finger t u j x) (hj : j<count u) (h : holds t u j x p)
    (zero : x.index 11=0) (row : x.index 16=a) (col : x.index 17=b) :
    ∃ y, Runs sc u cell x y 13 ∧ Touched t u j x y ∧ holds t u j y (p.switch a b) := by
  obtain ⟨w,v⟩ := load sc f h
  obtain ⟨y,g,m,res⟩ := switchRun sc u v ((w.same 11 (by decide)).trans zero)
    ((w.same _ (by decide)).trans f.unit) ((w.same _ (by decide)).trans row)
    ((w.same _ (by decide)).trans col)
  obtain ⟨tch,done⟩ := store sc ((f.move w).move m) hj res
  have k : Untouched x y 22 23 :=
    ⟨fun _ h=>(m.same _ h).trans (w.same _ h),m.field.trans w.field,m.val.trans w.val,m.res.trans w.res⟩
  refine ⟨_,(straight sc u x loadOps).seq (g.seq (straight sc u y storeOps)),
    ⟨((k.changed t u).shrink (by decide)).trans tch.frame,?_,tch.next⟩,done⟩
  intro i hi ne
  have q := tch.other i hi ne
  have := flagHigh t u.n
  have := margin t u
  exact ⟨q.1.trans (k.same _ (by omega)),q.2.trans (k.same _ (by omega))⟩

end Replay
end PortChart
