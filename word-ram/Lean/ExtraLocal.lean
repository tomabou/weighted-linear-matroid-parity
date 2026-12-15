import ExtraEngine

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! An active panel arrives with its first action already classified.
Its extension to the two loops requires just three cases returning to
the old engine. No termination or dual-update hypotheses are added. -/
namespace ExtraLocal
open Lean.Grind ParityGuard ParitySenderTrack ParityBud ParityLayout
  ParityBridge ParityPad ParityCollision ParityCode ParityExplore ParityDefect
  ParityDial ParityFrontier ParityUnperturb ParityLoop ParityHunt ParityNavigate
  ExtraEngine
variable {F P Q S T W : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {d : Engine F Q S T} {sc : Scalars P} {π : Forget Q P}
  {J : T → Prop} {I : S → Prop} {a : Addon F Q S T W}

structure Common (u : Input F P) (d : Engine F Q S T) (a : Addon F Q S T W)
    (J : T → Prop) : Prop where
  combine : ∀ w i j, meet (a.view w) = some (i,j) →
    root (a.view w).units i = root (a.view w).units j →
    let t := a.combine w i j
    J t ∧ (d.view t).B = (a.view w).B ∧
      ParityFrontierRound.Fold (ends (lines u)) (a.view w) (d.view t)
  expose : ∀ w, meet (a.view w) = none → ∀ i j,
    discover (a.view w) = some (i,j) →
    Outside (a.view w).g i j → (a.view w).g.role i = .plus →
    (a.view w).g.role j = .idle → (a.view w).graph.edge i j →
    let t := a.expose w i j
    J t ∧ (d.view t).B = (a.view w).B ∧ Grow (ends (lines u)) (a.view w) (d.view t) j

/-- Legacy exchange obligations, retained to test fixed-slot constructions. -/
structure Edges (u : Input F P) (sc : Scalars P) (π : Forget Q P)
    (d : Engine F Q S T) (a : Addon F Q S T W) (I : S → Prop) (J : T → Prop)
    (good : ∀ w, Valid u (a.view w)) : Prop extends Common u d a J where
  augment : ∀ w, Basis (matrix u) u.rows (a.view w).B →
    0 < defect (a.view w).B (lines u) → ∀ i j (f : meet (a.view w) = some (i,j))
      (diff : root (a.view w).units i ≠ root (a.view w).units j),
    let s := a.augment w i j
    ∃ l : Transfer (a.view w) i j (d.read s),
      let z := exchange (good w) f diff l
      ParityInvariant.Trace u sc π z ∧
        (ParityInvariantCarry.Follow u sc π z → 0 < defect (d.read s) (lines u) → I s)

/-- The augment operation may retire dummy coordinates on the chosen
path and reserve new gate labels outside the old axes. -/
structure EdgesVia (u : Input F P) (sc : Scalars P) (π : Forget Q P)
    (d : Engine F Q S T) (a : Addon F Q S T W) (I : S → Prop) (J : T → Prop)
    (good : ∀ w, Valid u (a.view w)) : Prop extends Common u d a J where
  augment : ∀ w, Basis (matrix u) u.rows (a.view w).B →
    0 < defect (a.view w).B (lines u) → ∀ i j, meet (a.view w) = some (i,j) →
    root (a.view w).units i ≠ root (a.view w).units j →
    let s := a.augment w i j
    ∃ z : Collision u (a.view w).B (d.read s) Q,
      Linked (a.view w) i j z ∧ ParityInvariant.Trace u sc π z ∧
        (ParityInvariantCarry.Follow u sc π z → 0 < defect (d.read s) (lines u) → I s)

variable (base : ParityNavigate.Local u sc π d I J) (good : ∀ w, Valid u (a.view w))
  (act : ∀ w, ¬ (meet (a.view w) = none ∧ discover (a.view w) = none))
  (links : EdgesVia u sc π d a I J good)

omit [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem via (legacy : Edges u sc π d a I J good) : EdgesVia u sc π d a I J good := by
  refine ⟨legacy.toCommon,?_⟩
  intro w basis pos i j f diff
  obtain ⟨l,tr,back⟩ := legacy.augment w basis pos i j f diff
  exact ⟨exchange (good w) f diff l,linkedExchange (good w) f diff l,tr,back⟩

include base good in
theorem commonRules (hops : Common u d a J) : Rules u (lift d a) (more J) := by
  constructor
  · intro t h
    cases t with
    | inl t => exact base.rules.valid t h
    | inr w => exact good w
  · intro t h
    cases t with
    | inl t => exact base.rules.merge t h
    | inr w => exact hops.combine w
  · intro t h
    cases t with
    | inl t => exact base.rules.discover t h
    | inr w => exact hops.expose w

include base in
theorem rules (legacy : Edges u sc π d a I J good) : Rules u (lift d a) (more J) :=
  commonRules base good legacy.toCommon

def extendVia : ParityNavigate.Local u sc π (lift d a) (more I) (more J) where
  even := base.even
  rules := commonRules base good links.toCommon
  load := by
    rintro (s|w) h b n
    · exact base.load s h b n
    · exact ⟨True.intro,rfl⟩
  census := Sum.elim base.census (fun _ => ⟨[],[]⟩)
  shape := by
    rintro (s|w) h e
    · exact base.shape s h e
    · exact False.elim (act w e)
  vert := Sum.elim base.vert (fun _ _ => .idle)
  cut := Sum.elim base.cut (fun _ _ => .idle)
  signs := by
    rintro (s|w) h e
    · exact base.signs s h e
    · exact False.elim (act w e)
  renew := by
    rintro (s|w) h e x f
    · exact base.renew s h e x f
    · exact False.elim (act w e)
  edits := by
    rintro (s|w) h e x f
    · dsimp only
      rw [ExtraEngine.next]
      exact base.edits s h e x f
    · exact False.elim (act w e)
  slots := by
    rintro (s|w) h
    · exact base.slots s h
    · exact links.augment w h.2.1 h.2.2

def extend (base : ParityNavigate.Local u sc π d I J) (good : ∀ w, Valid u (a.view w))
    (act : ∀ w, ¬ (meet (a.view w) = none ∧ discover (a.view w) = none))
    (legacy : Edges u sc π d a I J good) :
    ParityNavigate.Local u sc π (lift d a) (more I) (more J) :=
  extendVia base good act (via good legacy)

#print axioms via
#print axioms commonRules
#print axioms rules
end ExtraLocal
