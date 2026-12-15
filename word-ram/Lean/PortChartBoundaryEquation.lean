import PortChartBoundaryShadow

/-! Explicit exchange equations on either side.  In the transposed
chart it is the new coefficients that change sign. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

open ParityBud ForestLine.CutShear
open ParityPivotDual (col diagonal)
open ParityTight (sep_symm)
variable {P : Type} [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : Nat→Nat→Bool} {q p u : Nat→P} {cs U V : List Nat}
  {a b k : Nat}

variable {W : List Nat} {m : Nat→Nat} {A B : Nat→Nat→F} {s : Nat→P}
  {d e z : Nat}


open ParityConnectPivot

def dual (M : Nat→Nat→F) (i j : Nat) := M j i
def contra (M : Nat→Nat→F) (i j : Nat) := -M j i

theorem dualPair (one : Pair M R C m) : Pair (dual M) C R m := by
  refine ⟨?_,fun i mi=>⟨(one.row _ mi).1,(one.row _ mi).2.1⟩⟩
  intro i mi
  have t:=one.col i mi
  refine ⟨t.1,t.2,?_⟩
  have e:=(one.row _ t.1).2.2
  rw [t.2] at e
  exact e

theorem dualOnly (one : Only M R C m) : Only (dual M) C R m := by
  refine ⟨dualPair one.1,?_⟩
  intro n o i mi
  have e:=one.2 n (dualPair o) _ (one.1.col _ mi).1
  rw [(one.1.col _ mi).2] at e
  exact (congrArg n e.symm).trans (dualPair o |>.row _ (one.1.col _ mi).1).2.1

theorem source (ex : Exchange X Y R C) (nx : X.Nodup)
    (mx : x∈R) : x∈X ∧ x∉Y := by
  obtain ⟨L,l,r⟩:=ex.parts
  have m:=l.symm.subset (List.mem_append_right _ mx)
  refine ⟨m,fun my=>?_⟩
  rcases List.mem_append.mp (r.subset my) with h|h
  · exact (List.nodup_append.mp (l.nodup_iff.mp nx)).2.2 x h x mx rfl
  exact ex.fresh _ h m

theorem leftLaw (ex : Exchange X Y R C) (nx : X.Nodup)
    (prd : ∀L,Product X Y L M N)
    (subset : V⊆X++U) (_out : ∀i∈V,i∉Y) (sep₀ : ∀i∈U,i∉X) :
    Equation M N R C U V := by
  intro x mx y my diff
  obtain ⟨L,l,r⟩:=ex.parts
  have ⟨xr,_⟩:=source ex nx mx
  have nd:=(List.nodup_append.mp (l.nodup_iff.mp nx)).2.2
  have e:=prd [y] _ xr y (by simp)
  unfold val at e
  rw [lin_perm _ r,lin_append,zero_lin L _ (by
    intro a ma
    have x₀:=nd _ ma _ mx
    have a₀:=l.symm.subset (List.mem_append_left _ ma)
    simp only [column,ite_eq_left a₀,ite_eq_right x₀]
    grind only)] at e
  have eq : lin C (fun i=>column X M x i*N i y)=lin C (fun i=>M x i*N i y) :=
    congr_lin _ (fun i mi=>by rw [show column X M x i=M x i from ite_eq_right
      (ex.fresh _ mi)])
  rw [eq] at e
  by_cases h : y∈U
  · rw [ite_eq_left h,←show column X M x y=M x y from ite_eq_right (sep₀ _ h)]
    grind only
  have hy:=(List.mem_append.mp (subset my)).resolve_right h
  rw [show column X M x y=0 by rw [column,ite_eq_left hy,ite_eq_right (Ne.symm diff)]] at e
  rw [ite_eq_right h];grind only

theorem rightLaw (ex : Exchange X Y R C) (nx : X.Nodup)
    (bas : Basis (column X M) X Y) (prd : ∀L,Product X Y L M N) :
    Equation (dual M) (contra N) C R X Y := by
  intro x mx y my diff
  obtain ⟨L,l,r⟩:=ex.parts
  have xr:=ex.fresh _ mx
  have cx:=r.symm.subset (List.mem_append_right _ mx)
  have e := reverseProd bas nx prd my x
  change column Y N y x=lin X (fun a=>column Y N y a*column X M a x) at e
  rw [lin_perm _ l,lin_append,show column Y N y x=0 by
    rw [column,ite_eq_left cx,ite_eq_right diff]] at e
  have first : lin L (fun z=>column Y N y z*column X M z x)=
      if y∈X then M y x else 0 := by
    split
    · next mem =>
      have ml:=(List.mem_append.mp (r.subset my)).resolve_right
        (fun u=>ex.fresh _ u mem)
      rw [←ParityCheck.pick L (fun i=>M i x) y ml (List.nodup_append.mp
        (l.nodup_iff.mp nx)).1]
      apply congr_lin
      intro z mz
      have zy:=r.symm.subset (List.mem_append_left _ mz)
      simp only [column,ite_eq_left zy,ite_eq_right xr,eq_comm]
    · next out =>
      apply zero_lin
      intro z mz
      have zy:=r.symm.subset (List.mem_append_left _ mz)
      have zx:=l.symm.subset (List.mem_append_left _ mz)
      have ne:z≠y:=fun q=>out (q ▸ zx)
      simp only [column,ite_eq_left zy,ite_eq_right ne,ite_eq_right xr]
      grind only
  have last : lin R (fun z=>column Y N y z*column X M z x)=
      -lin R (fun z=>dual M x z*contra N z y) := by
    have zz : lin R (fun _=> (0:F))=0 := zero_lin _ _ (fun _ _=>rfl)
    rw [show -lin R (fun z=>dual M x z*contra N z y)=
        lin R (fun _=> (0:F))-1*lin R (fun z=>dual M x z*contra N z y) by
          rw [zz];grind only,←subtract]
    apply congr_lin
    intro z mz
    have ne:=(source ex nx mz).2
    simp only [column,ite_eq_right ne,ite_eq_right xr,dual,contra]
    grind only
  rw [first,last] at e
  unfold dual at *
  grind only

#print axioms dualPair
#print axioms dualOnly
#print axioms source
#print axioms leftLaw
#print axioms rightLaw
end PortChart.Boundary
