import ParityImmPanel
import ParityImmStatic
import ParityImmSpeed
import ParityImmGeometry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! After a double contact execute a measured dial on the actual
enlarged matrix. No remaining collision, step size, representation
or schedule is taken as input. -/
namespace ImmDial
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityPad ParityCollision ParityBridge ImmReady
  ParityNonzero ImmBuild ParityGrowthWave ParityGuard ImmPanel ParityDial ParityClipRay
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)

def config (t : ParityInit.Table Nat F) (z : Result P) (r g a : Nat) : Settings (Lex P) where
  ds := [g/2]
  us := cuts u t
  zs := []
  t := fun _ => (row u t r,col u t r)
  caps := []
  buds := [D u]
  velocity := ImmSpeed.velocity u t z g a (t.B++[row u t r])
  fee := fun _ => 1
  other := []

include b v in
omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem link (i j : Nat) (nz : table u t r g a i j ≠ 0)
    (same : (front u t z r g a).block i = (front u t z r g a).block j) :
    (∃ k ∈ [g/2], (i,j) = (row u t r,col u t r)) ∨
    (rate (ImmSpeed.vert u t z g a i) + rate (ImmSpeed.vert u t z g a j) = 0 ∧
      ∀ k ∈ g/2::cuts u t, ImmDual.sets S (T u) g a k i ≠ ImmDual.sets S (T u) g a k j →
        (Role.minus = Role.idle)) := by
  have inner (hi : i = T u ∨ i = g ∨ i = a) (hj : j = T u ∨ j = g ∨ j = a) :
      rate (ImmSpeed.vert u t z g a i) + rate (ImmSpeed.vert u t z g a j) = 0 ∧
      ∀ k ∈ g/2::cuts u t, ImmDual.sets S (T u) g a k i ≠ ImmDual.sets S (T u) g a k j →
        Role.minus = Role.idle := by
    have nd := b.nd
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at nd
    have di : i ≠ D u := by grind
    have dj : j ≠ D u := by grind
    constructor
    · rw [ImmSpeed.vert,if_neg di,if_pos hi,ImmSpeed.vert,if_neg dj,if_pos hj]
      rfl
    intro k hk ne
    apply False.elim
    apply ne
    rcases List.mem_cons.mp hk with e|m
    · simp [ImmDual.sets,e,ImmDual.inside,hi,hj]
    · rw [ImmSpeed.old u b k m,b.off k m i (by simp; grind),b.off k m j (by simp; grind)]
  rcases ImmGeometry.inside u b sc v i j nz same with ⟨hi,hj,eq,org⟩|dum|⟨e,f⟩|⟨e,f⟩
  · have c := ParityClipInitial.self_cut u sc v org eq
    have n : i/2 ≠ g/2 := fun e => ImmSpeed.clear u b g (by simp) (e ▸ c)
    refine .inr ⟨?_,?_⟩
    · rw [ImmSpeed.unchanged u b i hi n,ImmSpeed.unchanged u b j hj (eq ▸ n)]
      simp [ParityClipInitial.dir,←eq,c,rate]
    intro k _ ne
    exact False.elim (ne (by rw [ImmStatic.incidence u b k i hi,ImmStatic.incidence u b k j hj,S,S,eq]))
  · exact .inl ⟨_,List.mem_cons_self,dum⟩
  · exact .inr (inner (.inl e) (.inr f))
  · exact .inr (inner (.inr f) (.inl e))

include v b w out
theorem signs : Signs u (panel u sc b v w out) (config u t z r g a)
    (ImmSpeed.vert u t z g a) (fun _ => .minus) := by
  constructor
  · rfl
  · rfl
  · change g/2::cuts u t = [g/2]++cuts u t++[]
    simp
  · simp [config]
  · simp [config,ParityLocalPivot.ordered]
  · exact ImmStatic.real u b
  · simp [config]
  · exact ImmStatic.dummy u b
  · exact ImmStatic.outside u b
  · exact ImmStatic.normal u b
  · exact ImmStatic.sparse u b
  · exact ImmStatic.separate u b
  · exact ImmStatic.df3 u b
  · intro k _
    obtain ⟨h₁,h₂⟩ := ImmSpeed.dummy u b
    change rate (ImmSpeed.vert u t z g a (row u t r)) +
      rate (ImmSpeed.vert u t z g a (col u t r)) = rate .minus
    unfold row col
    split <;> rw [h₁,h₂] <;> rfl
  · simp [config]
  · exact fun _ _ => rfl
  · exact ImmSpeed.pair u b sc w
  · exact ImmSpeed.source u b
  · rfl
  · simp
  · exact ImmSpeed.speed u b _
  · exact link u sc b v
  · exact ImmGeometry.axes u b sc v
  · exact ImmGeometry.covered u b sc v
  · exact ImmSpeed.exposed u b _
  · exact fun i m _ => ImmGeometry.live u sc v r g i m
  · exact ImmStatic.donor u b
  · exact ImmStatic.bare u b
  · intro x hx
    obtain rfl := List.mem_singleton.mp (show x ∈ [D u] from hx)
    exact ImmSpeed.fixed u b _
  · intro x hx i j h₁ h₂ n₁ n₂ k hk ne
    obtain rfl := List.mem_singleton.mp (show x ∈ [D u] from hx)
    exact False.elim (ImmSpeed.freeze u b (t.B++[row u t r]) i j h₁ h₂ n₁ n₂ k hk ne)

theorem next (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (lines u)) :
    ∃ δ, delta (panel u sc b v w out) (config u t z r g a) (scalars sc) = some δ ∧
      Fired (setup (ImmPanel.valid u sc b v w out) (signs u sc b v w out)) δ :=
  fire (scalars sc) even (ImmPanel.valid u sc b v w out) v.basis pos
    (miss u sc b v w out) (neutral u sc b v w out) (signs u sc b v w out)

#print axioms link
#print axioms signs
#print axioms next
end ImmDial
