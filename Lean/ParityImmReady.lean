import ParityImmData
import ParityImmMatrix

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Fix two globally unused names above the whole block of reserved
source slots. Both orientations use the same dummy names.
-/
namespace ImmReady
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityGrowthFork
  ParityPriceMotion ParityPricePlain ParityPriceDigits ParityCollision ParityBud

variable {F P : Type} (u : Input F P)

def T := 4 * count u
def D := 4 * count u + 1

theorem large (i : Nat) (hi : i = T u ∨ i = D u) : count u ≤ i/2 := by
  unfold T D at hi; omega

theorem fresh (i : Nat) (hi : i = T u ∨ i = D u) : i ∉ ends (lines u) :=
  fun m => Nat.not_lt_of_ge (large u _ hi) (axis u i m)

variable [Field F] [DecidableEq F] [IntModule P] [LE P]
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat}

structure Ready (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P)
    (r g a : Nat) : Prop where
  data : ImmData.Data u t z r g a
  nd : [D u,T u,g,a].Nodup
  off : ∀ k ∈ cuts u t, ∀ i ∈ [T u,D u,g,a], S k i = false
  eq : physical u t z.h z.time g = physical u t z.h z.time a
  orient : ImmMatrix.Data t.M t.B t.N r g a (T u) (D u) ∨
    ImmMatrix.Data (ParityProjection.turn t.M) t.N t.B r g a (T u) (D u)

theorem different (d : ImmData.Data u t z r g a) : [D u,T u,g,a].Nodup := by
  have g₁ := axis u g d.memG
  have a₁ := axis u a d.memA
  have ne := d.ga
  simp only [D,T,List.nodup_cons,List.mem_cons,List.not_mem_nil,_root_.not_or]
  simp
  omega

theorem clearBlock (d : ImmData.Data u t z r g a) (k : Nat) (hk : k ∈ cuts u t)
    (i : Nat) (hi : i ∈ [T u,D u,g,a]) : S k i = false := by
  obtain ⟨lt,src⟩ := enabled u t k hk
  have ng : g/2 ≠ k := by
    intro e
    have := d.normal
    rw [e] at this
    exact Bool.false_ne_true (this.symm.trans src)
  have na := d.together
  simp only [S,decide_eq_false_iff_not]
  simp only [T,D,List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem wide (d : ImmData.Data u t z r g a) (k : Nat) (hk : k ∈ cuts u t)
    (i : Nat) (hi : i ∈ [T u,D u,g,a]) : ParityGrowthWide.S u k i = false := by
  have eq := clearBlock u d k hk i hi
  have lt := (enabled u t _ hk).1
  have g₁ := axis u g d.memG
  have a₁ := axis u a d.memA
  simp only [S,decide_eq_false_iff_not] at eq
  simp only [ParityGrowthWide.S,decide_eq_false_iff_not]
  simp only [T,D,List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem price (d : ImmData.Data u t z r g a) :
    physical u t z.h z.time g = physical u t z.h z.time a := by
  rw [depth_value,depth_value,d.same,d.together]

variable [DecidableEq P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (sc : Scalars P) (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)

include v in
omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem build (d : ImmData.Data u t z r g a) : Ready u t z r g a := by
  have ft := fresh u (T u) (.inl rfl)
  have fd := fresh u (D u) (.inr rfl)
  rw [v.part.mem_iff,List.mem_append,_root_.not_or] at ft fd
  refine ⟨d,different u d,clearBlock u d,price u d,?_⟩
  rcases d.matrix with ⟨br,ng,na,rg,ra⟩ | ⟨nr,bg,ba,gr,ar⟩
  · exact .inl ⟨v.panel,br,ng,na,d.ga,rg,ra,ft.1,fd.2⟩
  · exact .inr ⟨fun i j nz => (v.panel j i nz).symm,nr,bg,ba,d.ga,gr,ar,ft.2,fd.1⟩

include v w in
theorem ready (m : immediate z = true) :
    Ready u t z (ImmData.parent z) (ImmData.gate z) (ImmData.child z) :=
  build u sc v (ImmData.actual u sc v w m)

#print axioms large
#print axioms fresh
#print axioms different
#print axioms clearBlock
#print axioms wide
#print axioms price
#print axioms build
#print axioms ready
end ImmReady
