import PortChartSweepMachine

/-! One logical graft per owner can account for the entire ordered
string of one-coordinate physical writes to that owner's side. The
grouped residual sparse factors are exactly equal, not merely close
under evaluation. -/
namespace PortCue
open Lean.Grind FiveStore StencilGraft
open PortChart.Exit.Sweeper (Cue Plays)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [DecidableEq F]
  {m : Sparse F} {s y z : Store F} {d r i : Nat} {H : List Nat} {c : Bool}

theorem safeUnion (left : Safe m d [i]) (right : Safe (push m d [i] a) d H) :
    Safe m d (i::H) := by
  refine ⟨left.1,fun q=>(List.mem_cons.mp q).elim (fun e=>left.2.1 (List.mem_singleton.mpr e)) right.2.1,?_⟩
  intro j q
  by_cases e : j=i
  · exact left.2.2 j (List.mem_singleton.mpr e)
  have h := (List.mem_cons.mp q).resolve_left e
  have law := right.2.2 j h
  simpa [push,e] using law

theorem merge (first : step s (op F c d r [i])=some y)
    (rest : step y (op F c d r H)=some z) :
    step s (op F c d r (i::H))=some z := by
  cases c with
  | false =>
    simp only [op,Bool.false_eq_true,ite_false,step] at first rest ⊢
    split at first
    · next h =>
      split at rest
      · next k =>
        have eq := Option.some.inj first
        subst y
        have whole : Safe s.left d (i::H) := safeUnion h.1 k.1
        have accept : step s (op F false d r (i::H))=
            some (rows s d (i::H) (rowCoeff (eval s) d r (i::H))) := by
          exact ite_eq_left (show Safe s.left d (i::H) ∧ eval s d r≠0 from ⟨whole,h.2⟩)
        obtain ⟨v,aa,bb⟩ := StencilGraft.decompose accept
        simp only [op,Bool.false_eq_true,ite_false,step,ite_eq_left h] at aa
        obtain rfl := (Option.some.inj aa).symm
        simp only [op,Bool.false_eq_true,ite_false,step,ite_eq_left k] at bb
        exact accept.trans (bb.symm.trans rest)
      contradiction
    contradiction
  | true =>
    simp only [op,ite_true,step] at first rest ⊢
    split at first
    · next h =>
      split at rest
      · next k =>
        have eq := Option.some.inj first
        subst y
        have whole : Safe s.right d (i::H) := safeUnion h.1 k.1
        have accept : step s (op F true d r (i::H))=
            some (cols s d (i::H) (colCoeff (eval s) d r (i::H))) := by
          exact ite_eq_left (show Safe s.right d (i::H) ∧ eval s r d≠0 from ⟨whole,h.2⟩)
        obtain ⟨v,aa,bb⟩ := StencilGraft.decompose accept
        simp only [op,ite_true,step,ite_eq_left h] at aa
        obtain rfl := (Option.some.inj aa).symm
        simp only [op,ite_true,step,ite_eq_left k] at bb
        exact accept.trans (bb.symm.trans rest)
      contradiction
    contradiction

def writes (c : Bool) (d r : Nat) (H : List Nat) : List Cue :=
  H.map fun i=>⟨c,d,r,i⟩

theorem replay (m : Plays N s (writes c d r (i::H)) z) :
    step s (op F c d r (i::H))=some z := by
  induction H generalizing s z i with
  | nil =>
    change Plays N s [⟨c,d,r,i⟩] z at m
    cases m with
    | fire _ step rest => cases rest;exact step
  | cons j H ih =>
    change Plays N s (⟨c,d,r,i⟩::writes c d r (j::H)) z at m
    cases m with
    | fire _ step tail => exact merge step (ih tail)

#print axioms merge
#print axioms replay
end PortCue
