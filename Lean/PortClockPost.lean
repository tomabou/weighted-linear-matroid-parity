import PortClockBatch

/-! Keep a transcript of the exact charged winning edge, packet
deadline, and decoded endpoints while building the new physical banks. -/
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
open PortRecordBank (start top Fixed)
open PortScanTariff (packet)
open PortLaneProofBill (orient)

theorem Renew.relocate (h : Renew prior δ y trees) (dest : Nat) :
    Renew prior δ (jump y dest) trees := by
  have keeps : Protected t D.u (x.index 2) y (jump y dest) :=
    ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩
  have held (i : Nat) : Fixed i y (jump y dest) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
  have b := h.heap
  have e := h.heap.send
  refine ⟨keeps.arena h.arena,h.signed,keeps.prepared h.arena h.active,
    h.dim,h.time,⟨b.pointer,b.high,⟨e.low,e.high,e.rows,e.cols,e.data,e.link,e.mid,e.stop,e.count⟩,
      b.words.next (held _),fun r s => ?_⟩,
    h.first,h.last,h.live,h.openChart,keeps.session h.arena h.armed⟩
  have v := b.bank r s
  exact ⟨v.toStable.next (held _) (Nat.le_refl _),v.exactOrder⟩

structure Fired (prior : PortRosterBootPC.Ready t cost D x) (e : Nat×Nat)
    (z : Ctrl F P) (trees : Trees) : Prop extends Renew prior (chosenTime prior e) z trees where
  tick : prior.toSorted.sample.timed D.sc=some (chosenTime prior e)
  positive : 0<chosenTime prior e
  winner : (FiveScan.run (task prior)).winner=some e
  value : z.field 1=FiveScan.lookup (task prior) e
  endpoints : pair z=orient (task prior) e

theorem Fired.relocate (h : Fired prior e z trees) (dest : Nat) :
    Fired prior e (jump z dest) trees :=
  ⟨h.toRenew.relocate dest,h.tick,h.positive,h.winner,h.value,h.endpoints⟩

theorem Landed.refilled (h : Landed prior e y) (wide : 128≤header t)
    (quiet : Silent prior) :
    ∃ z trees, Runs D.sc D.u (refill t) y z (15*D.N*packet t D.u.n) ∧
      Fired prior e z trees := by
  obtain ⟨pos,s,op⟩ := h.ready quiet
  obtain ⟨z,trees,r,b,k,f⟩ := refillRun h.toChart wide s op
  exact ⟨z,trees,r,b,h.tick,pos,h.winner,(congrFun f 1).trans h.value,k.trans h.endpoints⟩

def fire (t : Table) := select t ;;ₚ refill t

theorem fireRun (p : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (quiet : Silent prior) :
    ∃ z e trees, Runs D.sc D.u (fire t) y z
      ((24*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧ Fired prior e z trees := by
  obtain ⟨v,e,a,h⟩ := selected p wide quiet
  obtain ⟨z,trees,b,f⟩ := h.refilled wide quiet
  refine ⟨z,e,trees,(a.seq b).mono ?_,f⟩
  unfold debit
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms Renew.relocate
#print axioms Fired.relocate
#print axioms Landed.refilled
#print axioms fireRun

end PortClockShift
