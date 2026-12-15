import PortChartMotionCap

/-! A lattice readout, one coordinate at a time. R x z means that the
chosen coordinate of twice x is the integer z. No finite radix map, positivity,
halving for odd words or numerical order on a single coordinate is assumed. -/
namespace WordSize
open Lean.Grind
structure Axis (X : Type) [IntModule X] where
  R : X → Int → Prop
  zero : R 0 0
  add : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b)
  neg : ∀ {x a}, R x a → R (-x) (-a)
  half : ∀ {x a}, R (x+x) (a+a) → R x a
  unique : ∀ {x a b}, R x a → R x b → a=b

namespace Axis
variable {X : Type} [IntModule X] {π : Axis X} {x y z : X} {B C D n : Nat}
def Small (π : Axis X) (B : Nat) (x : X) := ∃ z, π.R x z ∧ z.natAbs ≤ B
def Whole (π : Axis X) (B : Nat) (x : X) := ∃ z : Int, π.R x (z+z) ∧ z.natAbs ≤ B

theorem empty (π : Axis X) (B : Nat) : π.Small B 0 := ⟨0,π.zero,Nat.zero_le _⟩

theorem Small.mono (h : π.Small B x) (le : B≤C) : π.Small C x :=
  let ⟨a,r,t⟩ := h; ⟨a,r,Nat.le_trans t le⟩

theorem Small.neg (h : π.Small B x) : π.Small B (-x) :=
  let ⟨a,r,t⟩ := h; ⟨_,π.neg r,by simpa using t⟩

theorem Small.add (h : π.Small B x) (g : π.Small C y) : π.Small (B+C) (x+y) :=
  let ⟨_,r,t⟩ := h; let ⟨_,s,u⟩ := g
  ⟨_,π.add r s,Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t u)⟩

theorem Small.sub (h : π.Small B x) (g : π.Small C y) : π.Small (B+C) (x-y) := by
  rw [show x-y=x+(-y) by grind]
  exact h.add g.neg

theorem Small.bound (h : π.Small B x) {a : Int} (r : π.R x a) : a.natAbs ≤ B :=
  let ⟨_,p,v⟩ := h; π.unique p r ▸ v

theorem Small.total {ι : Type} (L : List ι) (p : ι → X)
    (h : ∀ i∈L, π.Small B (p i)) : π.Small (L.length*B) (L.map p).sum := by
  induction L with
  | nil => exact π.empty _
  | cons i L ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j m => h j (List.mem_cons_of_mem _ m))

theorem Whole.exact (h : π.Whole B (x+x)) : π.Small B x :=
  let ⟨_,r,t⟩ := h; ⟨_,π.half r,t⟩

theorem Whole.small (h : π.Whole B x) : π.Small (B+B) x :=
  let ⟨_,r,t⟩ := h; ⟨_,r,Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t t)⟩

theorem Whole.neg (h : π.Whole B x) : π.Whole B (-x) := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨-a,by rw [show -a + -a = -(a+a) by omega]; exact π.neg r,by simpa using t⟩

theorem Whole.add (h : π.Whole B x) (g : π.Whole C y) : π.Whole (B+C) (x+y) := by
  obtain ⟨a,r,t⟩ := h
  obtain ⟨b,s,u⟩ := g
  exact ⟨a+b,by rw [show a+b+(a+b)=a+a+(b+b) by omega];exact π.add r s,
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t u)⟩

theorem Whole.sub (h : π.Whole B x) (g : π.Whole C y) : π.Whole (B+C) (x-y) := by
  rw [show x-y=x+(-y) by grind]
  exact h.add g.neg

theorem Whole.twice (h : π.Small B x) : π.Whole B (x+x) :=
  let ⟨a,r,t⟩ := h;⟨a,π.add r r,t⟩

/-- Interval certification of arbitrary signed words. -/
theorem Small.fits (h : π.Small B x) (m : B<2^n) :
    ∃ a, π.R x a ∧ -(2^n : Int)<a ∧ a<(2^n : Int) := by
  obtain ⟨a,r,t⟩ := h
  have : (B : Int)<2^n := by exact_mod_cast m
  exact ⟨a,r,by omega,by omega⟩

end Axis
end WordSize
