import PortDeepFresh
import BoardPositionDrop
import BoardFreshen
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

open PortChart.Exit (Station)
open PortOwnerView (View)
theorem refreshed (view : View a b tag labels) (w : Books P) :
    View (priced a w) (priced b w) tag labels :=
  ⟨view.shelf,rfl,view.roles,view.side,view.candidate,view.active,view.owns,view.together,
    view.prev,view.gate,view.tags,view.anchors⟩

theorem freshen (h : Station sc u f w) : h.freshen.desk=priced f.desk w := rfl

theorem trimHeight (zero : w.q k=0) : H (Station.forgetKey w k)=H w := by
  funext i
  change w.p i-ParityShieldPort.depth w.sets w.q (w.cs.erase k) i=
    w.p i-ParityShieldPort.depth w.sets w.q w.cs i
  rw [Station.eraseDepth zero]

theorem trim (zero : w.q k=0) (old : Exact u.n R x a w)
    (left : ∀i∈b.shelf.axes,i∈a.shelf.axes) : Exact u.n R x b (Station.forgetKey w k) := by
  intro i hi
  rw [trimHeight zero,old _ (left i hi)]

theorem freshenRun (h : Station sc u f w) (p : Ready t u R x st rr w b labels num past)
    (wide : 128≤header t) (view : View f.desk b f.mark labels)
    (old : Exact u.n R x f.desk w) (sign : PortShadow.Signed u.n R x f.desk w) :
    ∃y,Runs sc u (transfer t true) x y (488*physical u.n+75) ∧ Spill t u R x y ∧
      Ready t u R y st rr w (priced b w) labels num past ∧
      View h.freshen.desk (priced b w) f.mark labels ∧
      Exact u.n R y h.freshen.desk w ∧ PortShadow.Signed u.n R y h.freshen.desk w := by
  have o : Exact u.n R x b w := fun i hi=>old _ (view.shelf ▸ hi)
  have s : PortShadow.Signed u.n R x b w := fun i hi=>sign _ (view.shelf ▸ hi)
  obtain ⟨y,r,c⟩:=spillRun sc p wide
  refine ⟨y,r,c,c.ready p wide o,refreshed view w,?_,?_⟩
  · intro i hi
    exact c.exact p wide o i (show i∈b.shelf.axes from view.shelf.symm ▸ (show i∈f.desk.shelf.axes from hi))
  intro i hi
  exact c.signed p wide s i (show i∈b.shelf.axes from view.shelf.symm ▸ (show i∈f.desk.shelf.axes from hi))

#print axioms refreshed
#print axioms freshen
#print axioms trimHeight
#print axioms trim
#print axioms freshenRun

end PortDeep
