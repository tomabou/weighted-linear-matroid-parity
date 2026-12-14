import PortClockLanded

/-! Type of the *reconstructed* four physical banks after the actual
positive clock. This uses the advanced task, not its previous heights. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move Closed)
open PortIndexPacket (price)
open PortLaunch.Records (ptr base)
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Layout Roster)
open PortRecordStart (classAt original roles output Payload)
open PortScanArena (Arena Protected Masked)
open PortRecordBank (Trees)
open PortLaneColdLaunch (Init)
open PortLaneActual (task)
open PortScanRecovered (roster pool labels)
open PortWalkPath (Prepared)
open PortFreshBank (Session)
open PortLaunch (desk frontline)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z m v w : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {cost : Cmd}
  {prior : PortRosterBootPC.Ready t cost D x} {δ : Lex P} {e : Nat×Nat}

structure Renew (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P) (y : Ctrl F P)
    (trees : Trees) : Prop where
  arena : Arena t D.u (x.index 2) y
  signed : Signed D y
  active : Active prior δ y
  dim : y.index 1=D.N
  time : price y 12=δ
  heap : PortRecordStart.Banks y D.u.n (x.index 2) (base t D) (shifted (task prior) δ) trees
  first : y.index 27=output t D.u
  last : y.index 30≤roles t D.u
  live : (prior.toSorted.sample.s.tick δ).desk.LiveState D.sc
  openChart : Opened prior δ
  armed : Ticking prior δ y

theorem Renew.payload (h : Renew prior δ y trees) :
    Payload y (base t D) (x.index 2)
      ((prior.toSorted.sample.s.tick δ).desk.ordered none prior.toSorted.sample.R prior.toSorted.sample.C) :=
  h.heap.words

#print axioms Renew.payload

end PortClockShift
