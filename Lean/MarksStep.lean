import PaidPorts

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Transport the sender ports and parity markings across a dual update
in which the new cut can acquire positive price. -/
namespace MarksStep
open ParityCode ParityGuard ParityBR ParityGrowth ParityCollision ParityBud
  ParityUnits ParitySenderPair ParitySenderTrack ParitySenderCuts ImmAtlas

variable {F P Q : Type} {u : Input F P} {B : List Nat} {h : Nat → Q}
  {G H H' : Graph Nat} {s : State} {r g a t d : Nat} {f f' : Frame Nat Nat Q}
  {U : Units f Nat} {c : Chart u B h G} {U' : Units f' Nat}

theorem preserve (b : Patch c s H r g a t d U) (A : Atlas U' H')
    (hRole : f'.role = f.role) (hBlock : f'.block = f.block)
    (hPrev : U'.prev = U.prev)
    (hJ : A.J = (ImmAtlas.atlas b).J) (hI : A.I = (ImmAtlas.atlas b).I)
    (hGate : A.gate = (ImmAtlas.atlas b).gate)
    (paths : ImmPath.Paths H' t d g a)
    (cover : ∀ p, H'.pos p → ∃ k, (source B k = true ∨ k = g/2) ∧
      ∀ i, p i → f.block i = k) :
    Local A ∧ Marks A := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro p hp i j hi hj
    obtain ⟨_,_,loc⟩ := cover p hp
    rw [hBlock]
    exact (loc _ hi).trans (loc _ hj).symm
  · intro x _
    rw [hJ]
    change Port H' (ImmAtlas.output t g a x) (ImmAtlas.output t g a x) x
    by_cases e : x=a
    · subst x
      rw [ImmAtlas.output,if_pos rfl]
      exact paths.out
    rw [ImmAtlas.output,if_neg e]
    exact onePort [x] x List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)
  · intro x y sx pr
    rw [hI,hJ,hGate]
    rw [hRole] at sx
    rw [hPrev,hBlock,b.prev,(ImmAtlas.cast b sx).1] at pr
    change Port H' ([input s g d (x/2)] ++ ImmAtlas.output t g a x) [input s g d (x/2)]
      (input s g d (x/2)) ∧ OneCut H' ([input s g d (x/2)] ++ ImmAtlas.output t g a x)
        [input s g d (x/2)]
    by_cases e : x=a
    · subst x
      rw [ImmAtlas.output,if_pos rfl,input,if_pos b.group.symm]
      exact paths.ins
    rw [ImmAtlas.output,if_neg e]
    refine ⟨onePort _ _ List.mem_cons_self ?_,.inl
      (fun _ _ i j => (List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm)⟩
    intro p hp m
    obtain ⟨k,hk,loc⟩ := cover p hp
    have q := (ImmAtlas.receives b pr).2.1.symm.trans (loc _ m)
    have sn := (b.law.ok _ _ pr).2.1
    rw [←q,sn] at hk
    exact (e ((ImmAtlas.key b sx).mp (hk.resolve_left (by decide)))).elim
  · intro q pos x _
    rw [hJ]
    change Odd q (ImmAtlas.output t g a x)
    by_cases e : x=a
    · rw [ImmAtlas.output,if_pos e]
      exact (paths.marks q pos).1
    rw [ImmAtlas.output,if_neg e]
    exact oddOne q x
  · intro q _ x _ _ _
    rw [hI]
    exact oddOne q (input s g d (x/2))

#print axioms preserve
end MarksStep
