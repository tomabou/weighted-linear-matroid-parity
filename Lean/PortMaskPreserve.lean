import PortMaskRoster
import PortStripsLayout
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Preserve the four ordered endpoint streams and their locator. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

variable {root : Nat}

theorem Account.bottomPair (o : Account t u h reg x y L)
    (extra : control t u.n+17≤reg.T) :
    y.index (control t u.n+15)=x.index (control t u.n+15) ∧
    y.index (control t u.n+16)=x.index (control t u.n+16) :=
  ⟨o.hi _ (by omega) (by omega) (by omega),o.hi _ (by omega) (by omega) (by omega)⟩

theorem Account.streams (o : Account t u h reg x y L)
    (a : PortStrips.Board t u root h.front.desk x)
    (ptr : x.index (control t u.n+16)=PortStrips.base u.n root)
    (l : control t u.n+17≤PortStrips.base u.n root) (r : PortStrips.output u.n root≤reg.T) :
    PortStrips.Board t u root h.front.desk y ∧
    y.index (control t u.n+16)=PortStrips.base u.n root ∧
    y.index (control t u.n+15)=x.index (control t u.n+15) := by
  have range:=a.floor
  obtain ⟨f,g⟩:=o.bottomPair (by omega)
  exact ⟨a.copy (fun i j k=>o.hi i (by omega) (by omega) (by omega)),g.trans ptr,f⟩

#print axioms Account.streams
end Masks
end PortTwin
