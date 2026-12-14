import BoardEpochFold
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}
open PortOrder (Bridge Branch ReadFrame contact)
open PortClockShift (Stable)
variable {lft rgt : Nat}
open PortPrefix (spent diff)
variable {q₁ q₂ q₃ : PortPrefix.Book F P}



open PortStrips (Moment Good)


open PortEpoch (Complete Charts)
open PortChart.Exit (OpenPhase Roots)
open PortChart.Exit.Reopen.Gauge (Corresponds)

theorem Panel.blank (h:Panel t D orig c rec x) : c.purse.cs=[] := by
  cases eq:c.purse.cs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨d,p⟩ := h.actual.phase.base.ports.cover a (by rw [eq];simp)
    rw [h.bare] at p
    contradiction

theorem bootCharts (h : PortOrder.Observed boot δ x i j trees) : Complete D (bornAt h) := by
  have init:=boot.toSorted.start
  have phase:= OpenPhase.actual init
  have r:=PortChart.Exit.rootsStart init
  refine ⟨fun _=>[],fun _ _=>[],Charts.start (start h).blank ?_ ?_ ?_⟩
  · exact (r.clock ⟨phase.base,phase.free,phase.even⟩ δ).awake i j
  · exact ((Corresponds.launch (u:=D.u) (sc:=D.sc) t orig).clock δ).awake i j
  change (PortLaunch.desk D.u D.sc t orig).shelf.B=_
  exact congrArg (fun s:ForestLine.Executable.Shelf F=>s.B) (PortLaunch.shelfRead init)

theorem Decision.charts {h:Pending t D orig c x} (d:Decision h b y i j) (first:Complete D c) :
    Complete D b := by
  obtain ⟨time,nn,_,snap⟩:=d.dated
  have desk:b.desk=(c.advance time).desk:=by
    change b.line.desk=(c.advance time).desk
    rw [←d.real.toPanel.actual.session.desk,snap]
    change c.log.desk.bump time=c.desk.bump time
    rw [h.actual.session.desk]
  obtain ⟨r,storage,m⟩:=first.advance h.actual.phase nn
  refine ⟨r,storage,Charts.start d.real.toPanel.blank ?_ ?_ ?_⟩
  · have old:=m.roots
    unfold Roots at old ⊢
    rw [show b.line.desk=(c.advance time).line.desk from desk]
    exact old
  · rw [show b.line.desk=(c.advance time).line.desk from desk]
    exact m.folios.correspon
  rw [show b.line.desk=(c.advance time).line.desk from desk]
  exact m.basis
#print axioms Decision.charts

end PortAtlas
