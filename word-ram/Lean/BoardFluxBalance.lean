import BoardFluxArc
namespace PortChart.Exit
open Lean.Grind ParityBridge
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
namespace Boundary.Flow
variable {F Q : Type} [Field F] [IntModule Q] [LE Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [OrderedAdd Q] [LT Q] [Std.LawfulOrderLT Q]
  {N : Nat→Nat→F} {x y t r a i j k : Nat} {S : Nat→Bool}
  {xs : List Nat} {d : Nat→Nat→Q} {p A : Nat→Q}
  {α : Nat→F}



theorem separate (xs : List Nat) (α f g j : Nat→F) :
    lin xs (fun i=>α i*(f i-g i-j i)) =
      lin xs (fun i=>α i*f i)-lin xs (fun i=>α i*g i)-lin xs (fun i=>α i*j i) := by
  induction xs with
  | nil => simp only [lin,List.map_nil,List.sum_nil];grind only
  | cons i xs ih =>
    simp only [cons_lin,ih]
    grind only

def Orthogonal (xs : List Nat) (α : Nat→F) (N : Nat→Nat→F) (y : Nat) :=
  lin xs (fun x=>α x*N x y)=0

structure Cone (d : Nat→Nat→Q) (p : Nat→Q) (xs : List Nat)
    (a : Nat) (h : Q) (α : Nat→F) (S : Nat→Bool) (N : Nat→Nat→F)
    (t r y : Nat) : Prop where
  front : d a t=h+p t → Orthogonal xs α N t
  back : (∃x∈xs, α x≠0 ∧ S x=false) → N y t≠0 → S a=false ∧
    (∀x∈xs, α x≠0 → S x=false) ∧ (d a r=h+p r→Orthogonal xs α N r)

variable {h : Q} (s : Shape d p S t r) (u : Tight d p N)
  (swap : ∀i j,N i j=N j i)
  (q : Ridge d p xs a h α) (fee : d a y=h+p y)
  (guard : Cone d p xs a h α S N t r y)

include s u q fee guard
theorem unclipped :
    lin xs (fun x=>α x*turn d p S N t r x y) =
    lin xs (fun x=>α x*tilt S N t r x y) := by
  apply congr_lin
  intro x m
  by_cases eq : d x y=p x+p y
  · rw [turn,close,ite_eq_left eq]
  rw [turn,close,ite_eq_right eq]
  by_cases live : α x≠0
  · have a₀ : N x y=0 := Classical.byContradiction (fun h=>eq (u _ _ h))
    have a₁ : angle S N t r x y=0 := by
      unfold angle
      split
      · rfl
      next off =>
        have van : N x t=0 ∨ N r y=0 := by
          by_cases e : N x t=0
          · exact .inl e
          exact .inr (Classical.byContradiction (fun f=>eq
            (arc s u q m live fee e f (Bool.eq_false_iff.mpr off)).1))
        rw [Field.div_eq_mul_inv]
        grind only
    have a₂ : angle S N t r y x=0 := by
      unfold angle
      split
      · rfl
      next off =>
        have van : N y t=0 ∨ N r x=0 := by
          by_cases e : N y t=0
          · exact .inl e
          have z:=Bool.eq_false_iff.mpr off
          have out:=(guard.back ⟨x,m,live,z⟩ e).1
          exact .inr (Classical.byContradiction (fun f=>eq (last s u q m live fee e f z out).1))
        rw [Field.div_eq_mul_inv]
        grind only
    rw [tilt,a₀,a₁,a₂]
    grind only
  have dead : α x=0 := Classical.byContradiction live
  rw [dead]
  grind only

theorem along : lin xs (fun x=>α x*angle S N t r x y)=0 := by
  by_cases used : ∃x∈xs,α x*angle S N t r x y≠0
  · obtain ⟨x,m,nz⟩ := used
    unfold angle at nz
    split at nz
    · grind only
    next off =>
      rw [Field.div_eq_mul_inv] at nz
      have miss:=Bool.eq_false_iff.mpr off
      have e:=arc s u q m (by grind only) fee (by grind only) (by grind only) miss
      have z := guard.front e.2
      change lin xs (fun i=>α i*N i t)=0 at z
      rw [show (fun i=>α i*angle S N t r i y)=(fun i=>(α i*N i t)*(N r y/N r t)) by
        funext i; rw [angle,ite_eq_right off,Field.div_eq_mul_inv,Field.div_eq_mul_inv];grind only,
        lin_right _ _ _,z]
      grind only
  apply zero_lin
  exact fun i mi=>Classical.byContradiction (fun e=>used ⟨i,mi,e⟩)

include swap
theorem across : lin xs (fun x=>α x*angle S N t r y x)=0 := by
  by_cases used : ∃x∈xs,α x*angle S N t r y x≠0
  · obtain ⟨x,m,nz⟩ := used
    unfold angle at nz
    split at nz
    · grind only
    next off =>
      rw [Field.div_eq_mul_inv] at nz
      have miss:=Bool.eq_false_iff.mpr off
      obtain ⟨out,all,orth⟩:=guard.back ⟨x,m,by grind only,miss⟩ (by grind only)
      have e:=last s u q m (by grind only) fee (by grind only) (by grind only) miss out
      have z := orth e.2
      change lin xs (fun i=>α i*N i r)=0 at z
      have eq : lin xs (fun i=>α i*angle S N t r y i)=
          lin xs (fun i=>(α i*N i r)*(N y t/N r t)) := by
        apply congr_lin
        intro i mi
        by_cases live : α i≠0
        · rw [angle,ite_eq_right (Bool.eq_false_iff.mp (all _ mi live)),swap r i,
            Field.div_eq_mul_inv,Field.div_eq_mul_inv]
          grind only
        have : α i=0 := Classical.byContradiction live
        grind only
      rw [eq,lin_right _ _ _,z]
      grind only
  apply zero_lin
  exact fun i mi=>Classical.byContradiction (fun e=>used ⟨i,mi,e⟩)

theorem turnEq (old : Orthogonal xs α N y) :
    Orthogonal xs α (turn d p S N t r) y := by
  unfold Orthogonal at *
  rw [unclipped s u q fee guard]
  unfold tilt
  rw [separate xs α (fun i=>N i y) (fun i=>angle S N t r i y)
    (fun i=>angle S N t r y i),old,along s u q fee guard,across s u swap q fee guard]
  grind only
end Boundary.Flow


#print axioms Boundary.Flow.turnEq
end PortChart.Exit
