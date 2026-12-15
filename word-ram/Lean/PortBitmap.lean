import PortPeelABI
import PortForcedMatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A resident bitmap fits the same 2N physical words as the peeling
window. Each side is scanned in increasing slot order. The output is
a permutation of the selected raw labels, independently of logical
list order. The unsupported case of duplicate logical labels is excluded. -/
namespace PortBitmap
open RollCode (Tape)
open PeelArray (Block bound)

variable {F : Type} {N p : Nat} {R C : List Nat} {x : Tape F}

structure Marked (N p : Nat) (R C : List Nat) (x : Tape F) : Prop where
  rows : ∀ i, i<N → (x.ix (p+i)≠0 ↔ i∈R)
  cols : ∀ i, i<N → (x.ix (p+N+i)≠0 ↔ i∈C)

def order (N : Nat) (R : List Nat) := (List.range N).filter (fun i => decide (i∈R))

theorem mem {i : Nat} : i∈order N R ↔ i<N ∧ i∈R := by simp [order]
theorem nodup (N : Nat) (R : List Nat) : (order N R).Nodup := List.nodup_range.filter _
theorem perm (nd : R.Nodup) (small : bound N R) : (order N R).Perm R :=
  ParityAcyclic.full nd (fun i hi => mem.mpr ⟨small i hi,hi⟩)
    (FiveScanCost.capacity (nodup _ _) (fun _ h => (mem.mp h).2))

theorem pair (nd : (R++C).Nodup) (small : bound N (R++C)) :
    (order N R).Perm R ∧ (order N C).Perm C :=
  ⟨perm (List.nodup_append.mp nd).1 (fun i h => small i (List.mem_append.mpr (.inl h))),
    perm (List.nodup_append.mp nd).2.1 (fun i h => small i (List.mem_append.mpr (.inr h)))⟩

theorem same (nd : (R++C).Nodup) (small : bound N (R++C)) :
    (order N R++order N C).Perm (R++C) :=
  (pair nd small).1.append (pair nd small).2

theorem boundBoth (N : Nat) (R C : List Nat) : bound N (order N R++order N C) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (fun h => (mem.mp h).1) (fun h => (mem.mp h).1)

#print axioms perm
#print axioms pair
#print axioms same
end PortBitmap
