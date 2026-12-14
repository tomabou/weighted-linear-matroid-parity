import RebuildLive
/-! The exact gated column or row repair on the current table.
A pending ancestor contains the donor; a pending disjoint branch
contains no recipient. No determinant or invertibility premise on
the output is required. -/
namespace RebuildGraft
open Lean.Grind ParityBud ParityBridge ParityConverse ParityRank ParityOptimal
  ParityProjection ParityConnectGate RebuildGeometry RebuildMove RebuildLive

variable {F P : Type} [Field F] [IntModule P]
  {s : State F P} {J v k H : Nat} {X Y : List Nat}

def graft (s : State F P) (k r : Nat) : State F P :=
  {s with M := if s.w.S k (s.w.t k).1
    then repair s.M r (bud s.w k) (s.w.S k)
    else turn (repair (turn s.M) r (bud s.w k) (s.w.S k))}

def BelowOrAway (w : World) (k J : Nat) :=
  (k ≠ J ∧ Below w.S k J) ∨ ∀ i, w.S k i = true → w.S J i = false

theorem trans {w : World} (p : Pending w H J)
    (lower : k ≠ H ∧ Below w.S k H) (hk : k ∈ w.keys) (hh : H ∈ w.keys) :
    BelowOrAway w k J := by
  rcases p with b|d
  · left
    refine ⟨?_,fun i h => b i (lower.2 i h)⟩
    intro e
    subst J
    have m := slotInside hk hh lower.1 lower.2 (budSlot w k)
    exact Bool.false_ne_true ((sides hk).2.symm.trans (b _ m))
  exact .inr (fun i h => d _ (lower.2 i h))

theorem live (f : Live s J v X Y) (r : Nat)
    (hk : k ∈ s.w.keys) (loc : BelowOrAway s.w k J) :
    Live (graft s k r) J v X Y := by
  refine ⟨⟨f.1.foot,?_,f.1.gap⟩,f.2⟩
  have nd := List.nodup_append.mp (List.nodup_cons.mp f.1.foot.nd).2
  apply free_minor _ _ _ nd.1 nd.2.1 (minorSize f)
  have free := minor_free _ _ _ f.1.det
  rcases loc with low|away
  · have b := slotInside hk f.1.foot.parent low.1 low.2 (budSlot _ _)
    have off := (sides hk).2
    let zero : Nat → Nat → F := fun _ _ => 0
    have rep : Represents zero [] [] [] X Y s.M zero := ⟨free,by simp,by simp⟩
    unfold graft
    dsimp only
    split
    · rename_i hr
      have d : bud s.w k ∈ Y := by
        have same : bud s.w k = (s.w.t k).2 := ite_eq_left hr
        exact same.symm ▸ (f.2 k hk).2.mpr (same ▸ b)
      exact (ParityInsertFlow.graft rep d nd.2.1 r off).pivot
    · rename_i hr
      have d : bud s.w k ∈ X := by
        have same : bud s.w k = (s.w.t k).1 := ite_eq_right hr
        exact same.symm ▸ (f.2 k hk).1.mpr (same ▸ b)
      exact (ParityInsertFlow.graft_row rep d r off).pivot
  apply ParityShieldDet.restrict free
  intro i hi j hj
  have off (x) (h : x ∈ X++Y) : s.w.S k x ≠ true :=
    fun inside => Bool.false_ne_true ((away _ inside).symm.trans
      (f.1.foot.inside x (List.mem_cons_of_mem _ h)))
  have l := off i (List.mem_append_left _ hi)
  have d := off j (List.mem_append_right _ hj)
  simp only [graft]
  split
  · simp [repair,d]
  simp [ParityProjection.turn,repair,l]

theorem waiting (f : Waiting s J v) (r : Nat) (hk : k ∈ s.w.keys)
    (loc : BelowOrAway s.w k J) : Waiting (graft s k r) J v := by
  obtain ⟨X,Y,l⟩ := f
  exact ⟨X,Y,live l r hk loc⟩

#print axioms trans
#print axioms live
#print axioms waiting
end RebuildGraft
