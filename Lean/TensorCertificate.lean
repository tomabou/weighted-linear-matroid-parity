import TensorKernel

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Characteristic transfer checked by integer coefficient comparison,
not interpolation.  p=0 is the cleared rational identity.  For each
exceptional prime use its modular identity, valid on every extension.
-/
namespace TensorCertificate
open Lean.Grind TensorBlocks TensorForms ParityBridge
attribute [local instance] Semiring.natCast Ring.intCast

variable {F T : Type} [Field F] {t : Table} {p : Nat}

def intSum (xs : List T) (f : T → Int) := (xs.map f).sum

def hit (z x y : Cell) := x.1=z.1 ∧ y.1=x.2 ∧ y.2=z.2
instance (z x y : Cell) : Decidable (hit z x y) := by
  unfold hit
  infer_instance

def raw (t : Table) (z x y : Cell) (k : Nat) : Int :=
  num (t.dst z k) * (num (t.src false k x) * num (t.src true k y))

def Certificate (t : Table) (p : Nat) : Prop :=
  ∀ z ∈ grid t.d t.d, ∀ x ∈ block t false, ∀ y ∈ block t true,
    (p : Int) ∣ intSum (List.range t.r) (raw t z x y) -
      (if hit z x y then (t.L:Int)^3 else 0)

theorem cast_sum (xs : List T) (f : T → Int) :
    (intSum xs f : F) = lin xs (fun x => (f x:F)) := by
  induction xs with
  | nil => exact Ring.intCast_zero
  | cons i xs ih =>
    change ((f i + intSum xs f : Int):F) = _
    rw [Ring.intCast_add,ih,cons_lin]

theorem transfer {a b : Int} (div : (p:Int) ∣ a-b) (zero : (p:F) = 0) :
    (a:F) = (b:F) := by
  obtain ⟨w,e⟩ := div
  have eq := congrArg (fun z : Int => (z:F)) e
  simp only [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,zero,Semiring.zero_mul] at eq
  grind

theorem cleared (cert : Certificate t p) (zero : (p:F) = 0) (nz : (t.L:F) ≠ 0)
    {z x y : Cell} (hz : z ∈ grid t.d t.d) (hx : x ∈ block t false) (hy : y ∈ block t true) :
    lin (List.range t.r) (fun k => value t.L (t.dst z k) *
      (value t.L (t.src false k x) * value t.L (t.src true k y))) =
      if hit z x y then (1:F) else 0 := by
  have eq := transfer (cert z hz x hx y hy) zero
  have simplify : lin (List.range t.r) (fun k => value t.L (t.dst z k) *
      (value t.L (t.src false k x) * value t.L (t.src true k y))) =
      (intSum (List.range t.r) (raw t z x y):F)*((t.L:F)⁻¹)^3 := by
    rw [cast_sum,←lin_right]
    apply congr_lin
    intro k _
    simp only [value,raw,Ring.intCast_mul]
    grind
  rw [simplify,eq]
  split
  · rw [Ring.intCast_pow,Ring.intCast_natCast]
    have cancel := Field.mul_inv_cancel nz
    grind
  · rw [Ring.intCast_zero,Semiring.zero_mul]

theorem pick {xs : List Nat} (nd : xs.Nodup) {i : Nat} (hi : i ∈ xs) (f : Nat → F) :
    lin xs (fun j => if j = i then f j else 0) = f i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [cons_lin]
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    by_cases e : a=i
    · subst a
      rw [if_pos rfl,zero_lin xs _ (by
        intro j hj
        rw [if_neg (show j ≠ i from fun je => na (je ▸ hj))]),Semiring.add_zero]
    rw [if_neg e,ih tail ((List.mem_cons.mp hi).resolve_left (Ne.symm e)),Semiring.add_comm,
      Semiring.add_zero]

theorem grid_sum (m n : Nat) (f : Cell → F) :
    lin (grid m n) f = lin (List.range m) (fun i => lin (List.range n) (fun j => f (i,j))) := by
  have gen (xs : List Nat) : lin (xs.flatMap fun i =>
      (List.range n).map fun j => (i,j)) f =
      lin xs (fun i => lin (List.range n) (fun j => f (i,j))) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,lin_append,ih,cons_lin]
      simp [lin,Function.comp_def]
  exact gen _

theorem column {z x : Cell} (hz : z ∈ grid t.d t.d) (hx : x ∈ block t false)
    (a : Data F) :
    lin (block t true) (fun y => (if hit z x y then (1:F) else 0) *
        (a (false,x)*a (true,y))) =
      if x.1=z.1 then a (false,x)*a (true,x.2,z.2) else 0 := by
  by_cases e : x.1=z.1
  · rw [if_pos e]
    change lin (grid t.b t.d) _ = _
    rw [grid_sum]
    have xb : x.2 ∈ List.range t.b := List.mem_range.mpr (grid_mem.mp hx).2
    have zd : z.2 ∈ List.range t.d := List.mem_range.mpr (grid_mem.mp hz).2
    rw [←pick List.nodup_range xb (fun i => a (false,x)*a (true,i,z.2))]
    apply congr_lin
    intro i _
    by_cases h : i=x.2
    · subst i
      simp only [hit,e,true_and,if_true]
      refine Eq.trans ?_ (pick List.nodup_range zd (fun j => a (false,x)*a (true,x.2,j)))
      apply congr_lin
      intro j _
      split <;> simp [Semiring.one_mul,Semiring.zero_mul]
    rw [if_neg h]
    exact zero_lin _ _ (by intros; simp [hit,h,Semiring.zero_mul])
  rw [if_neg e]
  exact zero_lin _ _ (by intros; simp [hit,e,Semiring.zero_mul])

theorem contract {z : Cell} (hz : z ∈ grid t.d t.d) (a : Data F) :
    lin (block t false) (fun x => lin (block t true) (fun y =>
      (if hit z x y then (1:F) else 0) * (a (false,x)*a (true,y)))) = product t.b a z := by
  have reduce := congr_lin (block t false) (fun x hx => column hz hx a)
  rw [reduce]
  change lin (grid t.d t.b) _ = _
  rw [grid_sum,swap_lin]
  apply congr_lin
  intro j _
  exact pick List.nodup_range (List.mem_range.mpr (grid_mem.mp hz).1)
    (fun i => a (false,i,j) * a (true,j,z.2))

theorem distribute (ks : List Nat) (xs ys : List Cell)
    (c : Nat → F) (l r : Nat → Cell → F) (a b : Cell → F) :
    lin ks (fun k => c k *
      (lin xs (fun x => l k x*a x) * lin ys (fun y => r k y*b y))) =
    lin xs (fun x => lin ys (fun y =>
      lin ks (fun k => c k*(l k x*r k y)) * (a x*b y))) := by
  simp only [←lin_right,←lin_left]
  rw [swap_lin ks ys,swap_lin xs ys]
  apply congr_lin
  intro y _
  rw [swap_lin ks xs]
  apply congr_lin
  intro x _
  apply congr_lin
  intro k _
  grind

theorem valid (cert : Certificate t p) (zero : (p:F) = 0) (nz : (t.L:F) ≠ 0) :
    Valid t F := by
  refine ⟨nz,?_⟩
  intro z hz a
  have d := distribute (List.range t.r) (block t false) (block t true)
    (fun k => value t.L (t.dst z k)) (fun k x => value t.L (t.src false k x))
    (fun k y => value t.L (t.src true k y)) (fun x => a (false,x)) (fun y => a (true,y))
  refine d.trans (Eq.trans ?_ (contract hz a))
  apply congr_lin
  intro x hx
  apply congr_lin
  intro y hy
  rw [cleared cert zero nz hz hx hy]

#print axioms cast_sum
#print axioms transfer
#print axioms cleared
#print axioms pick
#print axioms grid_sum
#print axioms column
#print axioms contract
#print axioms distribute
#print axioms valid
end TensorCertificate
