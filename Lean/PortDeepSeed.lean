import PortDeepCopy
import PortPackNumber
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}

theorem seedRun (sc : Scalars P) (p : Ready t u R x st rr book b labels num past)
    (wide : 128≤header t) (align : ∀i∈b.shelf.axes,b.s.g.h i=H book i) :
    ∃y,Runs sc u (transfer t false) x y (488*physical u.n+75) ∧
      Frame x y R u.n ∧ Exact u.n R y b book := by
  obtain ⟨y,r,m⟩:=transferRun sc p wide false
  refine ⟨y,r,⟨m.ix,m.field,m.res,fun i _=>m.val i⟩,?_⟩
  intro i mi
  exact (m.read _ (p.plan.bound _ mi)).trans ((p.plan.prices _ mi).trans (align _ mi))

theorem packedRun (sc : Scalars P) {h : PortChart.Exit.Harvest F P}
    {routes : Nat→List Nat} (p : Ready t u R x st rr (PortGauge.Trim.Pack.book u h)
      (PortGauge.Trim.Pack.desk u h routes) labels num past) (wide : 128≤header t) :
    ∃y,Runs sc u (transfer t false) x y (488*physical u.n+75) ∧
      Frame x y R u.n ∧ Exact u.n R y (PortGauge.Trim.Pack.desk u h routes)
        (PortGauge.Trim.Pack.book u h) := by
  exact seedRun sc p wide (fun _ _=>rfl)

#print axioms seedRun
#print axioms packedRun

end PortDeep
