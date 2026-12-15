import PortPivotRemaining

/-! The masked physical pivot can be written one row at a time. No index-set lookup or hidden determinant operation is needed. The pivot row is cleared last, after its original entries have been consumed. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [LE P]
variable {A : Nat → Nat → F} {rs xs : List Nat} {p : Nat → P} {q : ParityInit.Table Nat F}
variable {i j k l : Nat}


def factor (M : Nat → Nat → F) (i j k : Nat) :=
  if k=j then (M i j)⁻¹ else -(M k j * (M i j)⁻¹)

def sweepEntry (M : Nat → Nat → F) (i j k l : Nat) : F :=
  if k=i ∨ l=j then 0 else if l=i then factor M i j k else M k l + factor M i j k * M i l

theorem rowBlank (v : ParityInit.Valid A rs xs p q) (outside : k ∉ q.B) (l : Nat) :
    q.M k l = 0 := Classical.byContradiction (fun nz => outside (v.panel _ _ nz).1)

theorem colBlank (v : ParityInit.Valid A rs xs p q) (outside : l ∉ q.N) (k : Nat) :
    q.M k l = 0 := Classical.byContradiction (fun nz => outside (v.panel _ _ nz).2)

theorem pivotFormula (v : ParityInit.Valid A rs xs p q) (nd : xs.Nodup)
    (nz : q.M i j ≠ 0) (k l : Nat) : (pivot q i j).M k l = sweepEntry q.M i j k l := by
  obtain ⟨hi,hj⟩ := v.panel _ _ nz
  obtain ⟨nx,ny,off⟩ := List.nodup_append.mp (v.part.nodup_iff.mp nd)
  have ne := off _ hi _ hj
  have j0 : j ∉ q.B := fun h => off _ h _ hj rfl
  have newB (r : Nat) : r ∈ (pivot q i j).B ↔ r=j ∨ r ≠ i ∧ r ∈ q.B := by
    change r ∈ j :: q.B.erase i ↔ _
    rw [List.mem_cons,nx.mem_erase_iff]
  have newN (c : Nat) : c ∈ (pivot q i j).N ↔ c=i ∨ c ≠ j ∧ c ∈ q.N := by
    change c ∈ i :: q.N.erase j ↔ _
    rw [List.mem_cons,ny.mem_erase_iff]
  by_cases bad : k=i ∨ l=j
  · rw [sweepEntry,ite_eq_left bad]
    apply Classical.byContradiction
    intro h
    obtain ⟨b,n⟩ := pivot_panel h
    rw [newB] at b
    rw [newN] at n
    omega
  by_cases bk : k ∈ (pivot q i j).B
  · by_cases nl : l ∈ (pivot q i j).N
    · rw [pivot_at bk nl,sweepEntry,ite_eq_right bad,exchange,factor,ratio,prior,
        Field.div_eq_mul_inv]
      by_cases ek : k=j
      · subst k
        rw [ite_eq_left rfl,ite_eq_left rfl,rowBlank v j0 l]
        split <;> grind
      · rw [ite_eq_right ek,ite_eq_right ek,prior]
        split <;> grind
    · have outside : l ∉ q.N := fun h => nl ((newN _).mpr (.inr ⟨by omega,h⟩))
      have li : l ≠ i := by rw [newN] at nl;omega
      have z : (pivot q i j).M k l=0 := Classical.byContradiction (fun h => nl (pivot_panel h).2)
      rw [z,sweepEntry,ite_eq_right bad,ite_eq_right li,colBlank v outside,colBlank v outside]
      grind
  · have outside : k ∉ q.B := fun h => bk ((newB _).mpr (.inr ⟨by omega,h⟩))
    have kj : k ≠ j := by rw [newB] at bk;omega
    have z : (pivot q i j).M k l=0 := Classical.byContradiction (fun h => bk (pivot_panel h).1)
    rw [z,sweepEntry,ite_eq_right bad,factor,ite_eq_right kj,rowBlank v outside,rowBlank v outside]
    split <;> grind

end PortChart

