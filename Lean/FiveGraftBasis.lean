import FiveGraft

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Verify the pivot rule as an actual exchange of columns in an
ordinary matrix. Row and nonbasic slots are separate axes, even if
their names coincide. At each exchange the entering column replaces
the leaving basis column and the latter takes its vacant slot. -/
namespace FiveGraftBasis
open Lean.Grind ParityBridge FiveGraft ParityProjection

variable {V F : Type} [Field F] [DecidableEq V]

def eye (i j : V) : F := if i = j then 1 else 0

def exchangeB (B N : V → V → F) (x y i j : V) := if j = x then N i y else B i j
def exchangeN (B N : V → V → F) (x y i j : V) := if j = y then B i x else N i j

structure Dictionary (R : List V) (B N A : V → V → F) : Prop where
  basis : Basis B R R
  solve : ∀ i ∈ R, ∀ j, mv B R (fun k => A k j) i = N i j

variable {R : List V} {A B N : V → V → F} {x y i : V}

theorem start (A : V → V → F) (nd : R.Nodup) : Dictionary R eye A A := by
  refine ⟨⟨rfl,nd,?_⟩,fun i hi j => ParityCheck.pick R _ i hi nd⟩
  intro z hz i hi
  exact (ParityCheck.pick R z i hi nd).symm.trans (hz i hi)

theorem image (A : V → V → F) (y : V) (nd : R.Nodup) (hx : x ∈ R)
    (z : V → F) (hi : i ∈ R) :
    mv (exchangeB eye A x y) R z i = A i y * z x + (if i=x then 0 else z i) := by
  unfold mv
  rw [lin_perm _ (List.perm_cons_erase hx),cons_lin,exchangeB,if_pos rfl]
  congr 1
  have same : lin (R.erase x) (fun j => exchangeB eye A x y i j * z j) =
      lin (R.erase x) (fun j => (if i=j then (1:F) else 0) * z j) := by
    apply congr_lin
    intro j hj
    have ne : j ≠ x := fun e => nd.not_mem_erase (e ▸ hj)
    rw [exchangeB,if_neg ne,eye]
  rw [same]
  split
  · rename_i eq
    apply zero_lin
    intro j hj
    have ne : i ≠ j := fun e => nd.not_mem_erase (eq ▸ e.symm ▸ hj)
    rw [if_neg ne]
    grind
  · rename_i ne
    exact ParityCheck.pick _ z i ((List.mem_erase_of_ne ne).mpr hi) (nd.erase _)

theorem local_basis (nd : R.Nodup) (hx : x ∈ R) (nz : A x y ≠ 0) :
    Basis (exchangeB eye A x y) R R := by
  refine ⟨rfl,nd,?_⟩
  intro z hz i hi
  have atx := hz _ hx
  have ati := hz _ hi
  rw [image A y nd hx z hx] at atx
  rw [image A y nd hx z hi] at ati
  have := Field.mul_inv_cancel nz
  grind

theorem local_solve (nd : R.Nodup) (hx : x ∈ R) (nz : A x y ≠ 0)
    (hi : i ∈ R) (j : V) :
    mv (exchangeB eye A x y) R (fun k => pivot A x y k j) i = exchangeN eye A x y i j := by
  rw [image A y nd hx _ hi]
  have := Field.mul_inv_cancel nz
  by_cases ei : i=x <;> by_cases ej : j=y <;>
    simp [pivot,exchangeN,eye,ParityBud.schur,ei,ej,Field.div_eq_mul_inv] <;> grind

theorem multiply (d : Dictionary R B N A) (x y : V)
    (v : V → F) (hi : i ∈ R) :
    mv (exchangeB B N x y) R v i = mv B R (mv (exchangeB eye A x y) R v) i := by
  rw [← mv_comp]
  apply congr_lin
  intro k hk
  dsimp only
  congr 1
  by_cases e : k = x
  · simp only [exchangeB,e,↓reduceIte,d.solve i hi y]
  simp only [exchangeB,if_neg e,eye]
  exact (ParityConverse.dot_pivot B R d.basis.2.1 k hk i).symm

theorem exchange (d : Dictionary R B N A) (hx : x ∈ R) (nz : A x y ≠ 0) :
    Dictionary R (exchangeB B N x y) (exchangeN B N x y) (pivot A x y) := by
  have nd := d.basis.2.1
  refine ⟨⟨rfl,nd,?_⟩,?_⟩
  · intro v h
    apply (local_basis nd hx nz).2.2 v
    apply d.basis.2.2
    intro i hi
    exact (multiply d x y v hi).symm.trans (h i hi)
  intro i hi j
  rw [multiply d x y _ hi]
  have changeRhs : mv B R (mv (exchangeB eye A x y) R (fun k => pivot A x y k j)) i =
      mv B R (fun k => exchangeN eye A x y k j) i :=
    mv_congr _ _ _ (fun _ hk => local_solve nd hx nz hk j)
  rw [changeRhs]
  by_cases e : j = y
  · simp only [exchangeN,e,↓reduceIte,eye]
    exact ParityConverse.dot_pivot B R nd x hx i
  simp only [exchangeN,if_neg e,d.solve i hi j]

def slots (xs : List V) := none :: xs.map some

omit [Field F] [DecidableEq V] in
theorem slots_nd (nd : R.Nodup) : (slots R).Nodup :=
  List.nodup_cons.mpr ⟨by simp,List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) nd⟩

/-- The second dictionary still has the two old slots. Restricting it
to the complementary slots is the definition of `FiveGraft.raw`. -/
def Twice (R : List V) (C : Option V → Option V → F) (x y : V)
    (Z : Option V → Option V → F) :=
  let B₁ := exchangeB eye C none none
  let N₁ := exchangeN eye C none none
  Dictionary (slots R) B₁ N₁ (pivot C none none) ∧
  Dictionary (slots R) (exchangeB B₁ N₁ (some x) (some y))
    (exchangeN B₁ N₁ (some x) (some y)) Z

theorem twice (nd : R.Nodup) (hx : x ∈ R) (C : Option V → Option V → F)
    (a : C none none ≠ 0) (b : pivot C none none (some x) (some y) ≠ 0) :
    Twice R C x y (pivot (pivot C none none) (some x) (some y)) := by
  have one := exchange (start C (slots_nd nd)) List.mem_cons_self a
  exact ⟨one,exchange one (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)) b⟩

variable {p : Block V}

theorem column_exchange (nd : R.Nodup) (ht : p.t ∈ R) (h : BT2 A p) :
    Twice R (adjoin A p) p.t p.d (second false A p) :=
  twice nd ht _ (denominators false h).1 (denominators false h).2

theorem row_exchange (nd : R.Nodup) (hd : p.d ∈ R) (h : BT2 (turn A) p) :
    Twice R (turn (adjoin (turn A) p)) p.d p.t (turn (second true (turn A) p)) :=
  twice nd hd _ (denominators true h).1 (denominators true h).2

#print axioms start
#print axioms image
#print axioms local_basis
#print axioms local_solve
#print axioms multiply
#print axioms exchange
#print axioms slots_nd
#print axioms twice
#print axioms column_exchange
#print axioms row_exchange
end FiveGraftBasis
