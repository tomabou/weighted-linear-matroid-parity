import ParityBare
import ParityGrowthWide
import ParityInvariantCarry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Executable first exchange, with a proof referring to the actual
chronology and the same basis. The noncomputable chart is proof-only. -/
namespace ParityRapid
open Lean.Grind ParityCode ParityPrice ParityGuard ParityPad ParityCollision ParityBud
  ParityPriceEvent ParityDefect ParityLoop ParityBare ParitySenderTrack ParitySenderPair
  ParityPriceDigits ParityHunt
variable {P F : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] (u : Input F P) (sc : Scalars P)
  (t : ParityInit.Table Nat F) (δ : Lex P)

def test (z : Nat × Nat) :=
  let a := initial u sc t.B
  decide (a.block z.1 ≠ a.block z.2 ∧ a.role z.1 = .plus ∧ a.role z.2 = .plus ∧
    t.M z.1 z.2 ≠ 0 ∧ (advance a δ).h z.1 + (advance a δ).h z.2 = 0)

def choose := (ParityPriceRun.panel t).find? (test u sc t δ)
def basis (z : Nat × Nat) := swap t.B t.N [z.1,z.2]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t δ} (v : Valid u sc t) (e : Event u sc t δ)
omit [DecidableEq P] in
theorem plain : Plain u (ParityGrowthWide.first u sc e v) :=
  ⟨rfl,rfl,rfl,rfl,ParityPriceMotion.nodup u t,rfl,ParityPriceMotion.enabled u t⟩

omit [Field F] [DecidableEq F] in
theorem reversed (i j : Nat) : basis t (i,j) = basis t (j,i) := by
  have hi : (fun x => decide (x ∈ [i,j])) = (fun x => decide (x ∈ [j,i])) := by
    funext x
    simp [or_comm]
  have hn : (fun x => decide (x ∉ [i,j])) = (fun x => decide (x ∉ [j,i])) := by
    funext x
    simp [and_comm]
  unfold basis ParityBare.swap stay ParityBare.take
  simp only [hi,hn]

variable {i j : Nat}
include e in
omit [LT P] [Std.LawfulOrderLT P] in
theorem picked (m : choose u sc t δ = some (i,j)) :
    Strong (initial u sc t.B) i j ∧ (graph u sc t δ).edge i j := by
  have a := List.mem_of_find?_eq_some m
  have b := List.find?_some m
  simp [ParityPriceRun.panel] at a
  simp only [test,decide_eq_true_eq] at b
  exact ⟨⟨b.1,b.2.1,b.2.2.1⟩,.inl ⟨a.1,a.2,b.2.2.2.1⟩,
    (boundary u sc e _ _ b.1).mpr b.2.2.2.2⟩

include e in
omit [LT P] [Std.LawfulOrderLT P] in
theorem exists_iff : (choose u sc t δ).isSome ↔ ParityGrowthEvent.Direct u sc t δ := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,f⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,picked u sc e f⟩
  · rintro ⟨i,j,⟨ne,si,sj⟩,edge,eq⟩
    have ok := (boundary u sc e _ _ ne).mp eq
    cases h : choose u sc t δ with
    | some z => rfl
    | none =>
      have no := List.find?_eq_none.mp h
      rcases edge with ⟨a,b,c⟩|⟨a,b,c⟩
      · exact False.elim (no (i,j) (by simp [ParityPriceRun.panel,a,b])
          (decide_eq_true ⟨ne,si,sj,c,ok⟩))
      · exact False.elim (no (j,i) (by simp [ParityPriceRun.panel,a,b])
          (decide_eq_true ⟨Ne.symm ne,sj,si,c,by dsimp; grind⟩))

include v e in
theorem hit (m : choose u sc t δ = some (i,j)) :
    ∃ z : Collision u t.B (basis t (i,j)) (Lex P),
      ParityInvariant.Trace u sc (drop P) z := by
  let p := ParityGrowthWide.first u sc e v
  have val := ParityGrowthWide.first_valid u sc e v
  obtain ⟨a,b⟩ := picked u sc e m
  obtain ⟨x,y,h,diff,sub⟩ := ParityGrowthWide.finish u sc e v ⟨i,j,a,b⟩
  have f := ParitySenderScan.found p.atlas p.dual (ParityExplore.dis val) h
  have l : p.g.role i = .plus := (ParityGrowthEvent.role u sc t.B δ i).trans a.2.1
  have r : p.g.role j = .plus := (ParityGrowthEvent.role u sc t.B δ j).trans a.2.2
  have o : Outside p.g i j := by
    change ParityGrowthWide.block u i ≠ ParityGrowthWide.block u j
    rw [ParityGrowthWide.outside u i (val.live _ l),ParityGrowthWide.outside u j (val.live _ r)]
    exact a.1
  have swap_eq : basis t (i,j) = swap p.B p.N (path p.atlas x y) := by
    rcases f.2.2 _ _ ⟨o,l,r⟩ b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact reversed _ _
  rw [swap_eq]
  exact ⟨_,ParityBare.history (plain u sc v e) val h diff sub (ParityPriceRun.ledger u sc v e)⟩

include v e in
theorem advance (m : choose u sc t δ = some (i,j)) :
    let B := basis t (i,j)
    ParityBridge.Basis (matrix u) u.rows B ∧
    defect t.B (lines u) = defect B (lines u) + 2 ∧
    (∃ z : Collision u t.B B (Lex P), Nonempty (ParityInvariantCarry.Follow u sc (drop P) z)) ∧
    (defect t.B (lines u) = 2 → Approved u (result u sc B) ∧ u.right (result u sc B)) := by
  obtain ⟨z,tr⟩ := hit u sc v e m
  obtain ⟨a,_,decr⟩ := update z v.basis
  refine ⟨a.1,decr,⟨z,ParityInvariantCarry.next tr v.basis⟩,?_⟩
  intro two
  obtain ⟨z',last⟩ := ParityInvariant.last tr v.basis two
  exact ParityLoop.exit sc (drop P) z' last v.basis (by omega)

#print axioms plain
#print axioms reversed
#print axioms picked
#print axioms exists_iff
#print axioms hit
#print axioms advance
end ParityRapid
