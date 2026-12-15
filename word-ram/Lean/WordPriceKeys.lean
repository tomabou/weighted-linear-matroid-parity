import WordPriceWidth
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


open WordRelative.Source
variable {W b : Nat} {table : TensorBlocks.Table}

theorem shrink {r : Lex P} (h : π.Whole A r) (p : π.Small (2*B) r) : π.Whole B r := by
  obtain ⟨z,g,_⟩ := h
  have := p.bound g
  exact ⟨z,g,by omega⟩

structure ClockSafe (π : Axis (Lex P)) (B : Nat) (s : Frontline F P) (w : Books P) : Prop where
  values : Window π B B s w
  origin : π.Small B s.desk.s.origin
  sender : Senders π B s.desk

theorem guarded (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (re : Reach table sc u x) :
    ClockSafe (mainAxis sc) (maxPrice u W) x.line x.book := by
  obtain ⟨ready,_,_,_,_⟩ := re.authorized
  obtain ⟨a,h,_⟩ := localBound big even legal input re
  have ok := seeded re
  obtain ⟨_,_,run⟩ := re.asRun ok
  obtain ⟨_,src,_⟩ := seedWindow big even legal ok input
  have sent := WordRelative.Main.senders ready.state.toRoundInvariant (input.lines even) (run.tether src)
  refine ⟨a,h,fun i role => shrink (sent i role) ?_⟩
  have m := ready.state.mounted.st.armed.ready.live.live role
  exact ((a.history _ m).sub h).mono (by omega)

theorem ClockSafe.structural (p : ClockSafe π B s w)
    (book : z.desk.s=s.desk.s) (axes : z.desk.shelf.axes=s.desk.shelf.axes) :
    ClockSafe π B z w := by
  refine ⟨p.values.structural book axes,by rw [book];exact p.origin,?_⟩
  unfold Senders
  rw [book];exact p.sender

theorem ClockSafe.deadline (p : ClockSafe π B s w) (hi : i∈s.desk.shelf.axes) (hj : j∈s.desk.shelf.axes) :
    π.Whole (2*B) (ParityGuard.deadline s.desk.s.g i j) := by
  let f := s.desk.s.g
  have v := (p.values.history i hi).add (p.values.history j hj)
  unfold ParityGuard.deadline
  dsimp only
  split
  · rename_i act
    have u := ((p.sender i act.1).add (p.sender j act.2)).add (Axis.Whole.twice p.origin)
    rw [show f.h i-s.desk.s.origin+(f.h j-s.desk.s.origin)+(s.desk.s.origin+s.desk.s.origin)=
      f.h i + f.h j by grind only] at u
    exact shrink u (v.mono (by omega))
  · exact (Axis.Whole.twice v).mono (by omega)

theorem ClockSafe.cap (p : ClockSafe π B s w) (ok : w.cap s.desk s.mark=some δ) :
    π.Whole B δ := by
  obtain ⟨k,g,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Axis.Whole.twice (p.values.face k (Books.won g).1)

theorem ClockSafe.timed (p : ClockSafe π B s w) (h : Station sc u s w)
    (ok : s.desk.timed (w.cap s.desk s.mark) sc=some δ) :
    π.Small (2*B) δ := by
  have v := h.armed.ready.live
  rcases ((Desk.exactly v.sparse).mp ok).1 with cap|⟨i,j,_,eq,active⟩
  · exact (p.cap cap).exact.mono (by omega)
  have ax := v.sparse.2 _ _ active
  have q := p.deadline (List.mem_append_left _ ax.1) (List.mem_append_right _ ax.2)
  rw [eq] at q
  exact q.exact

theorem storedWord (legal : u.Legal) (val : (mainAxis sc).Small B δ)
    (le : B≤32*maxPrice u W) :
    ∃ z : WordRAM.Word (width u W), δ.main + δ.main = z.val • sc.unitW := by
  obtain ⟨n,r,k⟩ := val
  exact ⟨⟨n,Nat.lt_of_le_of_lt (Nat.le_trans k le) (room u W legal)⟩,r⟩

#print axioms guarded
#print axioms ClockSafe.timed
#print axioms storedWord
end WordSize

