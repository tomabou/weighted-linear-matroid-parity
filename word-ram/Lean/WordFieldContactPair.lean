import WordField
import PortChartContact

/-! Physical renaming preserves the *unique* matching certified at
contact, not just the nonzero determinant. This lets the numeric
transaction work on actual Directory IDs rather than a supplied
matching order or the legacy identity numbering. -/
namespace WordField.ContactPair
open Lean.Grind
open ParityNonzero (Pair Only)
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F]
  {A B : Nat→Nat→F} {R C : List Nat} {m f g : Nat→Nat}

def physicalMate (f g m : Nat→Nat) : Nat→Nat := fun i=>f (m (g i))

theorem physical (h : Only A R C m) (inv : ∀i∈R++C,g (f i)=i)
    (matrix : ∀i∈R,∀j∈C,B (f i) (f j)=A i j) :
    Only B (R.map f) (C.map f) (physicalMate f g m) := by
  have li (i : Nat) (mi : i∈R):g (f i)=i:=inv i (List.mem_append_left _ mi)
  have ri (i : Nat) (mi : i∈C):g (f i)=i:=inv i (List.mem_append_right _ mi)
  have memberR {i : Nat} (mi : i∈R.map f) : g i∈R ∧ f (g i)=i := by
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mi
    rw [li _ mx]
    exact ⟨mx,rfl⟩
  have memberC {i : Nat} (mi : i∈C.map f) : g i∈C ∧ f (g i)=i := by
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mi
    rw [ri _ mx]
    exact ⟨mx,rfl⟩
  constructor
  · constructor
    · intro i mi
      obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mi
      obtain ⟨mc,back,nz⟩:=h.1.row x mx
      simp only [physicalMate,li _ mx,ri _ mc,back,matrix _ mx _ mc]
      exact ⟨List.mem_map_of_mem mc,trivial,nz⟩
    intro i mi
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mi
    obtain ⟨mr,back⟩:=h.1.col x mx
    simp only [physicalMate,ri _ mx,li _ mr,back]
    exact ⟨List.mem_map_of_mem mr,trivial⟩
  intro n hn i mi
  let n' := fun i=>g (n (f i))
  have nr : Pair A R C n' := by
    constructor
    · intro x mx
      obtain ⟨mC,back,nz⟩:=hn.row (f x) (List.mem_map_of_mem mx)
      obtain ⟨mem,ret⟩:=memberC mC
      exact ⟨mem,by simp only [n',ret,back,li _ mx],
        by rw [←matrix _ mx _ mem,ret];exact nz⟩
    intro x mx
    obtain ⟨mR,back⟩:=hn.col (f x) (List.mem_map_of_mem mx)
    obtain ⟨mem,ret⟩:=memberR mR
    exact ⟨mem,by simp only [n',ret,back,ri _ mx]⟩
  have v:=h.2 n' nr (g i) (memberR mi).1
  change g (n (f (g i)))=m (g i) at v
  rw [(memberR mi).2] at v
  have v':=congrArg f v
  rw [(memberC (hn.row i mi).1).2] at v'
  exact v'

#print axioms physical
end WordField.ContactPair
