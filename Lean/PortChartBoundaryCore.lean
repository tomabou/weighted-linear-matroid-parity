import PortChartAmbientReplay

/-! A single nonzero pre-pivot cell, seen through inverse coordinates.
No full matching or regularity of an unspecified minor is assumed. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

theorem colProd (prd : ∀L, Product X Y L M N) (ndY : Y.Nodup)
    (mi : i∈X) (j : Nat) :
    column X M i j = mv (column X M) Y (fun a=>column Y N a j) i := by
  by_cases hj : j∈Y
  · rw [←ParityCheck.pick Y (column X M i) j hj ndY]
    apply congr_lin
    intro a _
    simp only [column,hj,ite_true]
    grind
  · change _ = lin Y _
    have e:=prd [j] i mi j (by simp)
    rw [e]
    apply congr_lin
    intro a _
    dsimp only
    rw [show column Y N a j=N a j from ite_eq_right hj]

theorem reverseProd (bas : Basis (column X M) X Y) (nx : X.Nodup)
    (prd : ∀L, Product X Y L M N) (mi : i∈Y) (j : Nat) :
    column Y N i j = mv (column Y N) X (fun b=>column X M b j) i := by
  apply ForestSquare.solutionUnique bas.2.2 (v:=fun a=>column Y N a j)
      (w:=mv (column Y N) X (fun b=>column X M b j)) _ i mi
  intro a ma
  rw [←colProd prd bas.2.1 ma j,←mv_comp]
  rw [←ParityCheck.pick X (fun b=>column X M b j) a ma nx]
  apply congr_lin
  intro b mb
  dsimp only
  rw [←colProd prd bas.2.1 ma b]
  simp only [column,mb,ite_true,eq_comm]

theorem occurs {f g : Nat→F} (hit : lin X (fun a=>f a*g a) ≠ 0) :
    ∃ a∈X,f a≠0 ∧ g a≠0 := by
  apply Classical.byContradiction
  intro no
  apply hit
  apply zero_lin
  intro a ma
  by_cases e : f a=0
  · grind
  have : g a=0 := Classical.byContradiction (fun t=>no ⟨a,ma,e,t⟩)
  grind

theorem different {f g : Nat→F} (nd : X.Nodup)
    (van : lin X (fun a=>f a*g a)=0)
    (mi : i∈X) (left : f i≠0) (right : g i≠0) :
    ∃ a∈X,a≠i ∧ f a≠0 ∧ g a≠0 := by
  rw [lin_perm _ (List.perm_cons_erase mi),cons_lin] at van
  have nz : lin (X.erase i) (fun a=>f a*g a)≠0 := by
    intro loss
    have := Field.mul_inv_cancel left
    grind
  obtain ⟨a,ma,e⟩:=occurs nz
  exact ⟨a,List.mem_of_mem_erase ma,(fun eq=>nd.not_mem_erase (eq ▸ ma)),e⟩

theorem rowProject (_mi : i∈X) (nz : column X M i j≠0) :
    j=i ∨ j∉X ∧ M i j≠0 := by
  by_cases m : j∈X
  · left
    by_cases e : j=i
    · exact e
    · simp [column,m,e] at nz
  · exact Or.inr ⟨m,by simpa [column,m] using nz⟩

theorem step (bas : Basis (column X M) X Y) (nx : X.Nodup)
    (prd : ∀L, Product X Y L M N)
    (mx : x∈X) (my : y∉X) (edge : M x y≠0)
    (missing : y∈Y → x∉Y → N y x=0) :
    ∃ a∈Y,∃ b,b∉Y ∧ (a=x ∨ a∉X ∧ a≠y ∧ M x a≠0) ∧
      (b=y ∨ b∈X ∧ b≠x ∧ M b y≠0) ∧ N a b≠0 := by
  by_cases hy : y∈Y
  · have eq:=reverseProd bas nx prd hy y
    have hit : mv (column Y N) X (fun b=>column X M b y) y≠0 := by
      rw [←eq]
      simp [column,hy]
      exact Ne.symm Field.zero_ne_one
    obtain ⟨b,mb,b1,b2⟩:=occurs hit
    have bn : b≠y := fun e=>my (e ▸ mb)
    obtain ⟨byY,nyb⟩:=(rowProject hy b1).resolve_left bn
    have bx : b≠x := by
      intro e
      subst b
      exact nyb (missing hy byY)
    have empty : mv (column X M) Y (fun a=>column Y N a b) x=0 := by
      rw [←colProd prd bas.2.1 mx b]
      simp [column,mb,bx]
    obtain ⟨a,ma,ay,xa,ab⟩:=different bas.2.1 empty hy
      (by simpa [column,my] using edge) b1
    refine ⟨a,ma,b,byY,?_,.inr ⟨mb,bx,by simpa [column,my] using b2⟩,
      by simpa [column,byY] using ab⟩
    exact (rowProject mx xa).imp_right fun e=>⟨e.1,ay,e.2⟩
  · have hit : mv (column X M) Y (fun a=>column Y N a y) x≠0 := by
      rw [←colProd prd bas.2.1 mx y]
      simpa [column,my] using edge
    obtain ⟨a,ma,xa,ay⟩:=occurs hit
    exact ⟨a,ma,y,hy,(rowProject mx xa).imp_right
      (fun e=>⟨e.1,(fun e=>hy (e ▸ ma)),e.2⟩),.inl rfl,
      by simpa [column,hy] using ay⟩

#print axioms colProd
#print axioms reverseProd
#print axioms occurs
#print axioms different
#print axioms rowProject
#print axioms step
end PortChart.Boundary
