import FiveStore
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A checked multi-target graft is exactly a sequence of singleton grafts
on the *actual* sparse store (not just equal as a dense matrix). Targets
may repeat. The first occurrence cancels the pivot coordinate, hence a
subsequent occurrence adds zero. Selector ownership is retained even
for a zero coefficient. Neither the guard nor a nonzero pivot is lost.
-/
namespace StencilGraft
open Lean.Grind FiveStore

def op (F : Type) (col : Bool) (d r : Nat) (H : List Nat) : Op F :=
  if col then .col d r H else .row d r H

variable {F : Type} [Field F] {s z : Store F} {m : Sparse F} {col : Bool}
  {i d r : Nat} {H : List Nat} {a b c : Vec F}

omit [Field F] in
theorem first (h : Safe m d (i::H)) : Safe m d [i] := by
  refine ⟨h.1,?_,?_⟩
  · intro bad;exact h.2.1 (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp bad)))
  intro k hk
  exact h.2.2 k (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hk)))

theorem later (h : Safe m d (i::H)) (a : Vec F) : Safe (push m d [i] a) d H := by
  have nd : d≠i := fun e => h.2.1 (by simp [e])
  refine ⟨by simp [push,nd,h.1],fun bad => h.2.1 (List.mem_cons_of_mem _ bad),?_⟩
  intro k hk
  by_cases hit : k=i
  · simp [permitted,push,hit]
  simpa [push,hit] using h.2.2 k (List.mem_cons_of_mem _ hk)

theorem mergePush (m : Sparse F) (d i : Nat) (H : List Nat)
    (sa : ∀ k, k∉[i] → a k=0) (sb : ∀ k, k∉H → b k=0)
    (sum : ∀ k, a k+b k=c k) :
    push (push m d [i] a) d H b = push m d (i::H) c := by
  funext k
  have eq := sum k
  by_cases hi : k=i
  · by_cases hh : k∈H
    · subst k
      simp [push,hh]
      grind
    have zero := sb k hh
    subst k
    simp [push,hh]
    grind
  have zero := sa k (by simp [hi])
  by_cases hh : k∈H
  · simp [push,hi,hh]
    grind
  simp [push,hi,hh]

theorem mergeShift (v : Vec F) (zero : a d=0) (sum : ∀ k, a k+b k=c k) :
    shift d b (shift d a v) = shift d c v := by
  funext k
  have eq := sum k
  unfold shift
  grind

theorem mergeRows (s : Store F) (zero : a d=0)
    (sa : ∀ k, k∉[i] → a k=0) (sb : ∀ k, k∉H → b k=0)
    (sum : ∀ k, a k+b k=c k) :
    rows (rows s d [i] a) d H b = rows s d (i::H) c := by
  simp only [rows,mergePush _ _ _ _ sa sb sum,List.map_map]
  congr 2
  funext v
  exact Prod.ext (mergeShift _ zero sum) rfl

theorem mergeCols (s : Store F) (zero : a d=0)
    (sa : ∀ k, k∉[i] → a k=0) (sb : ∀ k, k∉H → b k=0)
    (sum : ∀ k, a k+b k=c k) :
    cols (cols s d [i] a) d H b = cols s d (i::H) c := by
  simp only [cols,mergePush _ _ _ _ sa sb sum,List.map_map]
  congr 2
  funext v
  exact Prod.ext rfl (mergeShift _ zero sum)

def coeff (v : Vec F) (d : Nat) (H : List Nat) (k : Nat) :=
  if k∈H then -(v k)/v d else 0

theorem sumCoeff (v u : Vec F) (pivot : v d≠0) (miss : d∉[i])
    (next : ∀ k, u k=v k+coeff v d [i] k*v d) (k : Nat) :
    coeff v d [i] k + coeff u d H k = coeff v d (i::H) k := by
  have keep : u d=v d := by rw [next];simp [coeff,miss,Semiring.zero_mul,Semiring.add_zero]
  have atK := next k
  have inv := Field.mul_inv_cancel pivot
  by_cases hit : k=i
  · subst k
    by_cases hh : i∈H <;> simp [coeff,hh,keep,Field.div_eq_mul_inv] at atK ⊢ <;> grind
  by_cases hh : k∈H <;> simp [coeff,hh,hit,keep,Field.div_eq_mul_inv] at atK ⊢ <;> grind

variable [DecidableEq F]

theorem decompose (success : step s (op F col d r (i::H))=some z) :
    ∃ y, step s (op F col d r [i])=some y ∧ step y (op F col d r H)=some z := by
  cases col with
  | false =>
    simp only [op,Bool.false_eq_true,if_false,step] at success ⊢
    split at success
    · next ok =>
        cases success
        let a := rowCoeff (eval s) d r [i]
        let y := rows s d [i] a
        have sa : ∀ k, k∉[i] → a k=0 := by intro k hk;simp [a,rowCoeff,hk]
        have h := first ok.1
        have nxt := fun k => rows_exact s d [i] a h sa k r
        have zero := sa d h.2.1
        have good : eval y d r≠0 := by
          change eval (rows s d [i] a) d r≠0
          rw [nxt,zero,Semiring.zero_mul,Semiring.add_zero];exact ok.2
        have safe : Safe y.left d H := later ok.1 a
        refine ⟨y,if_pos ⟨h,ok.2⟩,?_⟩
        rw [if_pos ⟨safe,good⟩]
        exact congrArg some (mergeRows s zero sa (fun k hk => by simp [rowCoeff,hk])
          (sumCoeff (fun k => eval s k r) (fun k => eval y k r) ok.2 h.2.1 nxt))
    contradiction
  | true =>
    simp only [op,if_true,step] at success ⊢
    split at success
    · next ok =>
        cases success
        let a := colCoeff (eval s) d r [i]
        let y := cols s d [i] a
        have sa : ∀ k, k∉[i] → a k=0 := by intro k hk;simp [a,colCoeff,hk]
        have h := first ok.1
        have nxt := fun k => cols_exact s d [i] a h sa r k
        have zero := sa d h.2.1
        have good : eval y r d≠0 := by
          change eval (cols s d [i] a) r d≠0
          rw [nxt,zero,Semiring.zero_mul,Semiring.add_zero];exact ok.2
        have safe : Safe y.right d H := later ok.1 a
        refine ⟨y,if_pos ⟨h,ok.2⟩,?_⟩
        rw [if_pos ⟨safe,good⟩]
        exact congrArg some (mergeCols s zero sa (fun k hk => by simp [colCoeff,hk])
          (sumCoeff (eval s r) (eval y r) ok.2 h.2.1 nxt))
    contradiction

theorem empty (success : step s (op F col d r [])=some z) : z=s := by
  have nop (m : Sparse F) (v : Vec F) : push m d [] v=m := by funext k;simp [push]
  cases col <;> simp only [op,Bool.false_eq_true,if_false,if_true,step] at success <;>
    split at success <;> first | contradiction | cases success
  · have sh (v : Vec F) : shift d (rowCoeff (eval s) d r []) v=v := by
      funext k; simp [shift,rowCoeff,Semiring.zero_mul,Semiring.add_zero]
    simp [rows,nop,sh]
  · have sh (v : Vec F) : shift d (colCoeff (eval s) d r []) v=v := by
      funext k; simp [shift,colCoeff,Semiring.zero_mul,Semiring.add_zero]
    simp [cols,nop,sh]

#print axioms mergePush
#print axioms mergeRows
#print axioms mergeCols
#print axioms sumCoeff
#print axioms decompose
#print axioms empty
end StencilGraft
