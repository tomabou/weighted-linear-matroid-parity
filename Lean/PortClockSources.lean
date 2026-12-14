import PortClockFirst
import PortScanMeta

/-! Reloading the static address and classifying in a shifted chart. The
bank rebuild itself is not free: the layout and input prices are read
from the actual post-tick tape. -/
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
open PortRecordStart (Sources Exterior)

def reread (t : Table) := PortScanMeta.fetch t ;;ₚ PortClass.cmd

structure Readback (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P)
    (y w : Ctrl F P) : Prop where
  frame : Exterior t D.u (x.index 2) y w
  src : Sources w D.u.n (shifted (task prior) δ)
  first : w.index 27=output t D.u
  last : w.index 30≤roles t D.u
  addr : w.index 23=base t D
  alloc : w.index 97=x.index 2

theorem Chart.ends (h : Chart prior δ y) :
    103≤output t D.u ∧ output t D.u+4*(4*D.u.n)≤base t D ∧
    base t D+D.N≤x.index 2 := by
  have loc := PortScanArena.order t D.u
  have le := h.arena.above
  unfold PortBill.physical at loc
  refine ⟨h.read.layout.lo,?_⟩
  unfold output base Job.N
  omega

theorem Readback.items (h : Chart prior δ y) (b : Readback prior δ y w) :
    Payload w (base t D) (x.index 2) (shifted (task prior) δ) := by
  refine ⟨h.payload.small,fun i m => ?_⟩
  obtain ⟨lo,hi⟩ := h.payload.small i m
  have after : roles t D.u+4*D.u.n≤ptr (base t D) i := by unfold roles ptr base Job.N;omega
  unfold PortLaunch.Records.Item
  rw [b.frame.keep _ (by omega) (by omega) (by omega),
      b.frame.keep _ (by omega) (by omega) (by omega),
      b.frame.vals _ (by omega),b.frame.vals _ (by omega)]
  exact h.payload.read i m

theorem Chart.reread (h : Chart prior δ y) :
    ∃ w, Runs D.sc D.u (PortClockShift.reread t) y w
      (PortScanMeta.fee D.N+1+(72*(4*D.u.n)+35)) ∧ Readback prior δ y w := by
  obtain ⟨v,f,a,b,k⟩ := PortScanMeta.fetchRun D.sc h.active.loaded.space
  have lo := h.read.layout.roles
  have hi := h.read.layout.sides
  have lo' := h.read.layout.lo
  have ready : PortClass.Start v (4*D.u.n) (roles t D.u) (extent t D.u)
      (output t D.u) (original D) (classAt (original D)) := by
    refine ⟨⟨(k _ (by decide) (by decide)).trans h.read.width,
      (k _ (by decide) (by decide)).trans h.read.rolePtr,
      (k _ (by decide) (by decide)).trans h.read.sidePtr,
      fun i lt =>(k _ (by omega) (by omega)).trans (h.read.roles i lt),
      fun i lt =>(k _ (by omega) (by omega)).trans (h.read.sides i lt)⟩,
      h.read.layout,(k _ (by decide) (by decide)).trans h.read.output⟩
  obtain ⟨w,c,d⟩ := PortClass.run D.sc D.u ready
  have all := h.ends
  have eq := b.trans h.arena.first
  have p := (k 23 (by decide) (by decide)).trans h.pointer
  have N : D.N=64*D.u.n := rfl
  have sr := d.sources D.positive (by omega) lo' (by omega)
    ((a.same 1 (by decide)).trans h.dim) (by omega) (by omega)
  have exactL (r s : Bool) : PortClass.group (4*D.u.n) (original D) (classAt (original D)) r s =
      PortRecordBank.labels (shifted (task prior) δ) r s :=
    PortRecordStart.sourceLabels prior.toLoaded r s
  rw [exactL,exactL,exactL,exactL] at sr
  refine ⟨w,f.seq c,⟨?_,fun i _ => congrFun (d.val.trans a.val) i,
    d.field.trans a.field,d.res.trans a.res⟩,
    ⟨sr.1,sr.2.1,sr.2.2.1,sr.2.2.2,d.order.1,?_⟩,d.start,?_,
    (d.keep _ (by decide) (by omega)).trans p,(d.keep _ (by decide) (by omega)).trans eq⟩
  · intro i low mid _
    have bound : output t D.u+4*(4*D.u.n)≤roles t D.u := by unfold roles output;omega
    apply Eq.trans (d.keep i (by omega) (by omega))
    by_cases e : i<10
    · exact a.same i (.inl e)
    exact k i (by omega) (by omega)
  · exact PortRecordStart.sendersEq (R:=PortLaunch.orderedR D) (C:=PortLaunch.orderedC D)
      rfl (fun i => rfl) (PortLaunch.canonicalAxes D).1.1
  have upper := d.bound
  have m := d.order
  have r := d.ir.stop
  have v := d.ic.stop
  unfold output at upper
  unfold roles;omega

#print axioms Chart.ends
#print axioms Readback.items
#print axioms Chart.reread

end PortClockShift
