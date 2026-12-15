import BoardLibraryTree
import BoardPositionPay
import PortLibraryFold
/-! Finite words are retained, not re-solved, on a cold release.
A forced recut writes a single new word row, even when that row
reuses the number of the just-vacated top-level key. -/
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

variable {storage : Nat→Nat→List Nat}

namespace Pocket

def shelve (pre : Frontline F P) (w : Books P) (xs : Legs)
    (r p t : Nat) (storage : Nat→Nat→List Nat) :=
  if Log.mustFold pre.desk p r then
    addVolumes w storage (signedInscribe pre.desk pre.mark (conduit r xs) t
      (indexWords pre w storage))
  else storage

local notation "C" => (conduit r xs)
local notation "V" => (put z mark pool w kids xs r p t d routes)
local notation "Pre" => (Frontline.mk z.desk mark pool)

theorem untouched (m : j∈w.cs) :
    shelve s w xs r p t storage j=storage j := by
  unfold shelve
  split
  · exact ite_eq_right (Nat.ne_of_lt (Desk.spareGt m))
  rfl

theorem filed (old : Library u (Pre) w routes storage)
    (hot : Signal z.desk r p → Library u (latch (Pre) (C) t d)
      (w.folder z.desk (C) t d) (extend z.desk w (C) routes)
      (addVolumes w storage (signedInscribe z.desk mark (C) t (indexWords (Pre) w storage)))) :
    Library u (V).result.front (V).result.book (V).pages
      (shelve (Pre) w xs r p t storage) := by
  unfold put Settlement.done shelve
  split
  next yes =>
    simp only [↓reduceIte]
    rw [Log.mustFold,decide_eq_true_eq] at yes
    exact hot yes
  next no =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact old

#print axioms untouched
#print axioms filed
end Pocket
end PortChart.Exit
