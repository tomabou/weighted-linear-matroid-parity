import BoardRestore
/-! The fresh-name bank is only consumed if the actual residual test fires. -/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs} [DecidableEq F] [DecidableEq P]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
include h a lay


theorem finishIf (seq : Along q G pool g e p xs)
    (ready : Partial (Z).desk sc) (rig : Rigid q G b)
    (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (names : Log.mustFold (Z).desk p r = true → s.FreePair t d) :
    Restored s ((Z).finishArm r p xs t d) sc δ (s.remaining b k m q xs) := by
  by_cases test : Log.mustFold (Z).desk p r = true
  · exact h.finish a lay seq ready rig guards (names test)
  rw [Log.finishArm,ite_eq_right test]
  have no : ¬Signal (Z).desk r p := by
    unfold Log.mustFold at test
    rw [decide_eq_true_eq] at test
    exact test
  exact ⟨h.history,h.clear a lay seq ready rig guards no,
    fun _ hi => (h.counts a lay).mem_iff.mp hi,h.debit a lay,Log.separate⟩
end Thread

theorem Break.restoreIf (a : Break s b k r g m sc δ) (good : Healthy b)
    (lay : Inside q G b k g) (rig : Rigid q G b) (geo : Intact s b k q)
    (f : Faces q b.M pool)
    (roster : ∀ l ∈ q.units,
      (s.spread b k m δ q (orient b k r g (q.mate q.t) m).2 (itinerary q b k g r m).length).desk.Resting
        sc (pool l) (s.offset+l))
    (names : Log.mustFold (s.reopen b k m δ q pool g r).desk
      (orient b k r g (q.mate q.t) m).2 r = true → s.FreePair t d) :
    Restored s (s.restore b k m δ q pool g r t d) sc δ
      (s.remaining b k m q (itinerary q b k g r m)) := by
  have good := ParentReady.ofHealthy good m
  have h := a.thread good lay f
  exact h.finishIf a lay (lay.sequence f) (h.partialState a lay good geo f roster) rig good.guards names

theorem Break.localRestore (a : Break s b k r g m sc δ) (good : ParentReady b k)
    (lay : Inside q G b k g) (rig : Rigid q G b) (geo : Intact s b k q)
    (f : Faces q b.M pool)
    (roster : ∀ l ∈ q.units,
      (s.spread b k m δ q (orient b k r g (q.mate q.t) m).2 (itinerary q b k g r m).length).desk.Resting
        sc (pool l) (s.offset+l))
    (names : Log.mustFold (s.reopen b k m δ q pool g r).desk
      (orient b k r g (q.mate q.t) m).2 r = true → s.FreePair t d) :
    Restored s (s.restore b k m δ q pool g r t d) sc δ
      (s.remaining b k m q (itinerary q b k g r m)) := by
  have h := a.thread good lay f
  exact h.finishIf a lay (lay.sequence f) (h.partialState a lay good geo f roster) rig good.guards names

#print axioms Break.localRestore
#print axioms Break.restoreIf
end BoardCalendar
