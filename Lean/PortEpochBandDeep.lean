import PortEpochBandEngine
import PortEpochDeep

/-! Tie cold re-entry and the coherent signed dispatcher to one recurrent
invariant and one installed RAM program. Both genuine-fusion and quiet
arms still have to supply their measured execution receipts. -/
namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Cmd addr)
open StencilPort (header)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortTracked (body)
open PortController (step)
open PortGauge.Trim.Yard (allocate)
open PortSeat (Restocked)
open PortChart.Exit.Chronicle (carried)
open PortEpoch (mass)
set_option maxRecDepth 7500

variable {K reject ret final fuel deg extra quiet fuse : Nat}
  {a : Recipe .rect (2*K) (4*K+1)} {price : Cmd}
  {mid gap tail site start : Program}
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P}

def BandOpens (a : Recipe .rect (2*K) (4*K+1)) (sc : Scalars P) (u : Input F P)
    (price : Cmd) (reject ret : Nat) (mid gap tail start : Program) (final : Nat) : Prop :=
  ∀ {x y : Ctrl F P} (c : Archive a.tab sc u x) {storage : Nat→Nat→List Nat},
      Cargo c →
      Restocked sc a.tab u c.bid c.base c.event (allocate a.tab u c.base c.event.board)
        c.path storage x y →
      y.pc=final → 2≤c.deficit → carried u c.event.ledger →
      ∃ z j, Segment (step (body a price reject ret mid gap tail) sc u) y z j ∧
        j≤5000*mass u.n ∧ ∃ s : Survey a.tab sc u (compactBlank u c.event c.path) z,
        BandRunning a.tab sc u start s ∧ PortEpoch.Installed c s

theorem Placed.bandDeep (link : Placed a price reject ret mid gap tail site final start quiet fuse)
    (legal : u.Legal) (wide : 128≤header a.tab)
    (cap : enough a.tab≤PortDispatchSteps.total a fuel)
    (bound : margin a.tab+(StencilPivotBuild.price a.tab+7000)≤extra)
    (opening : BandOpens a sc u price reject ret mid gap tail start final)
    (clock : BandQuiet a sc u price reject ret mid gap tail site final fuel deg extra start quiet wide)
    (birth : BandBirth a sc u price reject ret mid gap tail site final fuel deg extra start fuse wide) :
    Deep a price reject ret mid gap tail site final fuel deg extra (BandRunning a.tab sc u start) := by
  refine ⟨opening,?_⟩
  intro v x c resident _ _ busy
  cases resident with
  | enter g p pc =>
    exact link.bandExecute legal wide cap bound clock birth g p pc busy

#print axioms Placed.bandDeep
end PortEpoch.Later.Selection

