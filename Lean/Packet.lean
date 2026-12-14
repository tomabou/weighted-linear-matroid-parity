import PickStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Package a successful rescan with its proof-relevant panel.
The two endpoints are read from the executable query. Classical choice
selects the panel witnessing the properties of those endpoints. -/
namespace Packet
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ParityDial ParityExplore
  ParityEncounter ParityGrowthFork
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)

structure Ticket (u : Input F P) (sc : Scalars P) where
  t : ParityInit.Table Nat F
  z : Result P
  y : ImmRun.Move F P
  i : Nat
  j : Nat
  p : Panel F (Lex P)
  h : Pending u sc t z
  m : immediate z = true
  performed : ImmRun.perform u sc t z = some y
  checked : ImmRun.Checked u sc h m y
  queried : RawStep.inspect u t z y = some (i,j)
  hit : PickStep.Hit u (t:=t) (z:=z) y p i j

noncomputable def enter {S : Type} (fallback : S) (t : ParityInit.Table Nat F)
    (z : Result P) (y : ImmRun.Move F P) : S ⊕ Ticket u sc := by
  classical
  exact match q : RawStep.inspect u t z y with
  | none => .inl fallback
  | some (i,j) =>
    if ok : ∃ (h : Pending u sc t z) (m : immediate z = true),
        ImmRun.perform u sc t z = some y ∧ ImmRun.Checked u sc h m y ∧
        PickStep.Selected u t z y i j then
      let a := ok.choose_spec.choose_spec
      .inr ⟨t,z,y,i,j,a.2.2.choose,ok.choose,ok.choose_spec.choose,a.1,a.2.1,q,
        a.2.2.choose_spec⟩
    else .inl fallback

theorem good {S : Type} (fallback : S) {t : ParityInit.Table Nat F}
    {z : Result P} {y : ImmRun.Move F P} (h : Pending u sc t z) (m : immediate z = true)
    (e : ImmRun.perform u sc t z = some y) (c : ImmRun.Checked u sc h m y) :
    ∃ k : Ticket u sc, enter u sc fallback t z y = .inr k ∧ k.t = t ∧ k.z = z ∧ k.y = y := by
  obtain ⟨i,j,q,hit⟩ := PickStep.choose u sc h m y c
  unfold enter
  split
  · rename_i bad
    rw [q] at bad
    contradiction
  · rename_i l r found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans q))
    rw [dif_pos ⟨h,m,e,c,hit⟩]
    exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem active {u : Input F P} {sc : Scalars P} (k : Ticket u sc) :
    ¬ (meet k.p = none ∧ discover k.p = none) := by
  rintro ⟨a,b⟩
  rcases k.hit.branch with ⟨_,q⟩ | ⟨_,q,_⟩
  · simp [a] at q
  · simp [b] at q

#print axioms good
#print axioms active
end Packet
