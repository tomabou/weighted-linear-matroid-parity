import ParityGrowthWave
import ParityPriceClosed

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Quantitative progress between successive dual updates on a plain
forest. No fuel bound on dual widths is assumed. A second positive
movement requires that at least one previously vacant line has acquired
a real entry. A second entry from the very same sender immediately
creates a same-tree collision.
-/
namespace ParityGrowthPhase
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityCollision ParityBud ParityPriceOffset ParityProgressNext
  ParityGrowthWave ParitySenderScan ParitySenderTrack

variable {F P Q : Type} {u : Input F P} {s r : State} {i j k : Nat} {B N : List Nat}
  {H : Nat → Q} {G : ParityBR.Graph Nat} (c : Chart u B H G)
  [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {M : Nat → Nat → F} {d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q}
  (off : ∀ i ∈ B, i ∉ N)

theorem shrinks (tr : Trace d c s r) : (vacant u r).length ≤ (vacant u s).length := by
  induction tr with
  | endAt => exact Nat.le_refl _
  | reveal _ _ eq _ ih =>
    have := descends (valid c (List.mem_of_find?_eq_some eq))
    omega

include off in
theorem double (a : Law u B H G s) (f : fresh u B H s i j) (edge : G.edge i j)
    (opposite : k/2 = j/2) (ne : k ≠ j) (both : G.edge i k) :
    let b := discover a f edge
    let w := units c b
    root w i = root w k ∧ find (atlas c b) d (pts u) ≠ none := by
  let b := discover a f edge
  let w := units c b
  have si := stable f f.1
  have sk : (frame u B H (install s i j)).role k = .plus := by
    rw [plus,opposite]
    exact ⟨f.2.2,.inr (by simp [install,ne])⟩
  have link : w.prev ((frame u B H (install s i j)).block k) = some i := by
    change (install s i j).parent (k/2) = _
    simp [install,opposite]
  have root_i : Root w ((frame u B H (install s i j)).block i) (root w i) :=
    (root_iff si).mpr rfl
  refine ⟨((root_iff sk).mp (.up link root_i)).symm,?_⟩
  intro m
  have no := (missed (atlas c b) d off (live u B H (install s i j))).mp m
  exact no i k ⟨fun h => otherLine f f.1 (Eq.trans h opposite),si,sk⟩ both

include off in
theorem exhausted {a : Law u B H G s}
    (listedAll : ∀ i j, M i j ≠ 0 → i ∈ ends (lines u) ∧ j ∈ ends (lines u))
    (tight : ∀ i j, i/2 ≠ j/2 → M i j ≠ 0 → H i + H j = 0 → G.edge i j)
    (m : find (atlas c a) d (pts u) = none) (w : (waiting c s).find? (check d) = none) :
    Closed (frame u B H s) M := by
  have unavailable : ∀ i j, fresh u B H s i j → ¬ G.edge i j :=
    fun i j f e => List.find?_eq_none.mp w _ (listed c a f e) ((test d off).mpr e)
  intro i j out conv zero
  apply Classical.byContradiction
  intro nz
  have e := tight i j out nz zero
  obtain ⟨hi,hj⟩ := listedAll i j nz
  rcases conv with x|x|x
  · exact (missed _ d off (live u B H s)).mp m i j ⟨out,x⟩ e
  · exact unavailable i j ⟨x.1,x.2,(live_iff u _).mp hj⟩ e
  · exact unavailable j i ⟨x.2,x.1,(live_iff u _).mp hi⟩ (c.rev _ _ e)

include off in
theorem change (tr : Trace d c s r) {b : Law u B H G r}
    (listedAll : ∀ i j, M i j ≠ 0 → i ∈ ends (lines u) ∧ j ∈ ends (lines u))
    (tight : ∀ i j, i/2 ≠ j/2 → M i j ≠ 0 → H i + H j = 0 → G.edge i j)
    (openNow : ¬ Closed (frame u B H s) M) (m : find (atlas c b) d (pts u) = none) :
    Closed (frame u B H r) M ∧ (vacant u r).length < (vacant u s).length ∧
    ∀ i j, Strong (frame u B H s) i j → ¬ G.edge i j := by
  obtain ⟨_,z⟩ := stop c d tr
  rcases z with ⟨x,y,yes⟩|⟨no,w⟩
  · rw [m] at yes
    contradiction
  have cls := exhausted c off listedAll tight no w
  refine ⟨cls,?_⟩
  cases tr with
  | endAt => contradiction
  | reveal a empty eq rest =>
    have lt := descends (valid c (List.mem_of_find?_eq_some eq))
    have le := shrinks c rest
    exact ⟨by omega,(missed _ _ off (live _ _ _ _)).mp empty⟩

variable (u : Input F P) [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {τ : Lex P} {h : Nat → Lex P}

structure Stable (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (h : Nat → Lex P) (τ : Lex P) (s : State) : Prop where
  nn : 0 ≤ τ
  df : DF u t h τ
  law : Law u t.B h (graph u t h τ) s
  cls : Closed (frame u t.B h s) t.M
  form : Form u sc t h τ
  whole : Exact sc h τ
  ledger : ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M (physical u t h τ)

theorem opening (v : ParityPriceEvent.Valid u sc t) :
    Stable u sc t (ParityGrowthEvent.base u sc t.B).h 0 ParityGrowth.start := by
  let h := (ParityGrowthEvent.base u sc t.B).h
  have eq : physical u t h 0 = h := by
    funext i
    rw [depth_value]
    split <;> grind
  refine ⟨by grind,?_,initial _ _ _ _,?_,beginForm u sc t,beginExact u sc t.B,?_⟩
  · change DF u t h 0
    unfold DF
    rw [eq]
    intro i j nz
    rw [ParityPriceMotion.zero_sep]
    exact ParityPriceEvent.feasible u sc v _ _ nz
  · intro i j out c z
    apply ParityPriceEvent.closed u sc v _ _ out _ z
    have link (i : Nat) : (frame u t.B h ParityGrowth.start).role i =
        (ParityGrowthEvent.base u sc t.B).role i := ParityGrowthEvent.role u sc t.B 0 i
    change Converging (frame u t.B h ParityGrowth.start) i j at c
    simpa only [Converging,link,ParityGrowthEvent.base] using c
  · change ParityInvariantPrice.Ledger _ _ _ _ _ _ (physical u t h 0)
    rw [eq]
    exact .first (halves sc) (project u sc) v

#print axioms shrinks
#print axioms double
#print axioms exhausted
#print axioms change
#print axioms opening
end ParityGrowthPhase
