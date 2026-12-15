import BoardPositionRead
/-! The exact two branches of the frontier following a signed release.
The hot branch has a concrete cut, endpoints, tie, complementary
corner, and live fresh labels. No hypothesis about the next search is
needed to obtain this fork. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
open ForestLine.Executable.Desk (Response)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout}


namespace Pocket
structure Split (a : Pocket F P) (sc : Scalars P) (u : Input F P)
    (w : Books P) (routes : Nat→List Nat) (t d : Nat) : Prop extends a.Entries w routes where
  safe : Double a.result.front.desk.shelf a.result.book
  detail : ∃ (pre : Frontline F P) (r p : Nat) (xs : Legs) (app : Turnstile sc u pre w),
    Fork app.corner.family r p (conduit r xs) ∧
    ParityGuard.Outside pre.desk.s.g r p ∧ Folios sc u pre w routes ∧ Double pre.desk.shelf w ∧
    a.result.spent=Log.mustFold pre.desk p r ∧
    (a.result.spent=false → a.result.front=pre ∧ a.result.book=w ∧ a.pages=routes) ∧
    (a.result.spent=true → Signal pre.desk r p ∧ pre.desk.s.before (conduit r xs)=some r ∧
      pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t d) ∧
      a.result.front=latch pre (conduit r xs) t d ∧
      a.result.book=w.folder pre.desk (conduit r xs) t d ∧
      a.pages=extend pre.desk w (conduit r xs) routes)

local notation "C" => (conduit r xs)
local notation "V" => (put z mark pool w kids xs r p t d routes)
local notation "Pre" => (Frontline.mk z.desk mark pool)

theorem splitPut (h : Turnstile sc u (Frontline.mk z.desk mark pool) w)
    (tree : Fork h.corner.family r p (conduit r xs))
    (out : ParityGuard.Outside z.desk.s.g r p)
    (old : Folios sc u (Pre) w routes) (both : Double z.desk.shelf w)
    (names : Log.mustFold z.desk p r=true→z.FreePair t d) :
    (V).Split sc u w routes t d := by
  have st : z.desk.s.before (C)=some r := Log.closedStem
  have use (hot : Log.mustFold z.desk p r=true) :
      z.desk.shelf.Fresh (z.desk.tag (C) t d) := by
    obtain ⟨ot,od,sep,_⟩ := names hot
    exact ⟨ot,od,sep⟩
  have spent : (V).result.spent=Log.mustFold z.desk p r := Settlement.spentDone
  refine ⟨entries,?_,(Pre),r,p,xs,h,tree,out,old,both,spent,?_,?_⟩
  · unfold put Settlement.done
    split
    next hot => exact Double.folded (use hot) h.corner.sparse h.escrow.toNetwork both st
    exact both
  · intro cold
    have no : Log.mustFold z.desk p r≠true := by rw [←spent,cold];decide
    unfold put Settlement.done;rw [ite_eq_right no]
    exact ⟨rfl,rfl,rfl⟩
  intro hot
  have yes := spent.symm.trans hot
  have truth : Signal z.desk r p := by rw [Log.mustFold,decide_eq_true_eq] at yes;exact yes
  refine ⟨truth,st,use yes,?_⟩
  unfold put Settlement.done;rw [ite_eq_left yes]
  exact ⟨rfl,rfl,rfl⟩

#print axioms splitPut
end Pocket
end PortChart.Exit
