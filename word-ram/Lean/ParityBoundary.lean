import ParityEntrance
import ParityF3

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# What survives the choice of entry

The crossing tight matrix can change entrywise. For any common part of
the old boundary containing both choices the surviving columns have
the same left kernel, even on a restriction of the exterior rows.
-/
namespace ParityBoundary
open Lean.Grind ParityBud ParityEntrance
variable {F P V K : Type} [Field F]

def eval (M : V → V → F) (zs : List V) (u : V → F) (y : V) :=
  (zs.map (fun z => u z * M z y)).sum

theorem linear {B C : V → V → F} {zs : List V} (u : V → F)
    {b y : V} {d : F} (eq : ∀ z ∈ zs, B z y = C z y - d * C z b) :
    eval B zs u y = eval C zs u y - d * eval C zs u b := by
  induction zs with
  | nil => simp [eval]; grind
  | cons z zs ih =>
    have hz := eq z List.mem_cons_self
    have h := ih (fun i he => eq i (List.mem_cons_of_mem _ he))
    simp only [eval,List.map_cons,List.sum_cons] at h ⊢
    rw [hz,h]
    grind

theorem killed {M : V → V → F} {zs : List V} (u : V → F) {a : V}
    (kill : ∀ z ∈ zs, M z a = 0) : eval M zs u a = 0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz := kill z List.mem_cons_self
    have h := ih (fun i he => kill i (List.mem_cons_of_mem _ he))
    simp only [eval,List.map_cons,List.sum_cons] at h ⊢
    grind

def null (M : V → V → F) (zs : List V) (u : V → F) (Y : V → Prop) (a : V) :=
  ∀ y, Y y → y ≠ a → eval M zs u y = 0

variable [IntModule P] [DecidableEq P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
variable {H Y : V → Prop} {S : K → V → Bool} {cs : List K} {w : K → P}
variable {h : V → P} {A : V → V → F} {r a b : V} {zs : List V}

def reduced (Q : V → V → P) (h : V → P) (A : V → V → F) (r a : V) :=
  tight Q h (partialStep Q h A r a)

theorem transfer (nest : ∀ j ∈ cs, Nested H (S j)) (hr : ¬H r)
    (outside : ∀ z ∈ zs, ¬H z) (inside : ∀ y, Y y → H y)
    (ha : Y a) (hb : Y b) (feas : Feasible (sep S w cs) h A)
    (pa : pivot (sep S w cs) h A r a) (pb : pivot (sep S w cs) h A r b)
    (u : V → F) (zero : null (reduced (sep S w cs) h A r a) zs u Y a) :
    null (reduced (sep S w cs) h A r b) zs u Y b := by
  let Q := sep S w cs
  have hi := inside _ ha
  have hj := inside _ hb
  have hp : tight Q h A r a ≠ 0 := by simp [Q,tight,pa.1,pa.2]
  have every : ∀ y, Y y → eval (reduced Q h A r a) zs u y = 0 := by
    intro y hy
    by_cases he : y = a
    · subst y
      apply killed
      intro z hz
      exact ((exchange feas (rectangle nest hr (outside z hz) hi hi) pa).2).trans
        (clear (y:=a) hp).2
    · exact zero y hy he
  intro y hy _
  have e : eval (reduced Q h A r b) zs u y =
      eval (reduced Q h A r a) zs u y -
      (tight Q h A r y / tight Q h A r b) * eval (reduced Q h A r a) zs u b := by
    apply linear
    intro z hz
    have ho := outside z hz
    exact delta feas (rectangle nest hr ho hi (inside _ hy))
      (rectangle nest hr ho hj (inside _ hy)) (rectangle nest hr ho hi hj) pa pb
  rw [every _ hy,every _ hb] at e
  change eval (reduced Q h A r b) zs u y = 0
  rw [e]
  grind

theorem same_kernel (nest : ∀ j ∈ cs, Nested H (S j)) (hr : ¬H r)
    (outside : ∀ z ∈ zs, ¬H z) (inside : ∀ y, Y y → H y)
    (ha : Y a) (hb : Y b) (feas : Feasible (sep S w cs) h A)
    (pa : pivot (sep S w cs) h A r a) (pb : pivot (sep S w cs) h A r b)
    (u : V → F) :
    null (reduced (sep S w cs) h A r a) zs u Y a ↔
      null (reduced (sep S w cs) h A r b) zs u Y b :=
  ⟨transfer nest hr outside inside ha hb feas pa pb u,
    transfer nest hr outside inside hb ha feas pb pa u⟩

theorem row_test (nest : ∀ j ∈ cs, Nested H (S j)) (hr : ¬H r)
    {z : V} (hz : ¬ H z) (inside : ∀ y, Y y → H y)
    (ha : Y a) (hb : Y b) (feas : Feasible (sep S w cs) h A)
    (pa : pivot (sep S w cs) h A r a) (pb : pivot (sep S w cs) h A r b) :
    (∀ y, Y y → y ≠ a → reduced (sep S w cs) h A r a z y = 0) ↔
    (∀ y, Y y → y ≠ b → reduced (sep S w cs) h A r b z y = 0) := by
  have ht : ∀ y ∈ [z], ¬H y := by simpa using hz
  have test := same_kernel nest hr ht inside ha hb feas pa pb (fun _ => 1)
  have eq : ∀ (M : V → V → F) y, eval M [z] (fun _ => 1) y = M z y := by
    intro M y
    simp only [eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind
  simpa only [null,eq] using test

open ParityF3
def exampleTable (i j : Nat) : F3 :=
  if i = 0 ∧ 2 ≤ j ∧ j ≤ 4 then 1 else if i = 1 ∧ j = 3 then 1 else 0

def flat (_ _ : Nat) := (0:Int)

theorem movement :
    pivot flat (fun _ => 0) exampleTable 0 2 ∧
    pivot flat (fun _ => 0) exampleTable 0 3 ∧
    reduced flat (fun _ => 0) exampleTable 0 2 1 4 = 0 ∧
    reduced flat (fun _ => 0) exampleTable 0 3 1 4 = 2 := by
  unfold pivot
  decide +kernel

#print axioms linear
#print axioms killed
#print axioms transfer
#print axioms same_kernel
#print axioms row_test
#print axioms movement
end ParityBoundary
