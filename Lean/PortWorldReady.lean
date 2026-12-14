import PortWorldFrame

/-! Produce the actual scanner request from a resident contracted
calendar. In particular the padding endpoint is not assumed active:
the partition certificate supplies its universal membership. -/
namespace PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


theorem zero (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    0∈f.desk.shelf.axes := by
  have p := h.phase.base.armed.ready.table.part
  rw [PortChart.Exit.graph,PortController.fullLabels u h.phase.even] at p
  apply Desk.realAxis (a:=f.desk)
  apply p.subset
  rw [List.mem_range]
  have := h.prepared.loaded.space.legal
  unfold PortController.span
  omega

theorem onSupport (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    StencilClipSpec.agrees f.desk.shelf.M (FiveStore.eval s) f.desk.shelf.rows f.desk.shelf.cols := by
  rw [←h.session.desk]
  exact h.prepared.matrix

def fromCircuit (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (raw : PortRefresh.Padded t D.u R x f.desk none trees) :
    Request t PortChart.skip D (setI x 2 R) :=
  ⟨f.desk,s,onSupport h,plan.perm,plan.clear,plan.bound,limit,plan.boundLanes raw.toFilled,
    zero h,plan.geo wide⟩

theorem formed (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (raw : PortRefresh.Padded t D.u R x f.desk none trees) :
    Padded (fromCircuit D h plan wide limit raw) x trees :=
  Padded.ofRaw h.arena ⟨plan.space,h.prepared.resident.buffer⟩ raw

#print axioms zero
#print axioms onSupport
#print axioms formed
end PortWorld
