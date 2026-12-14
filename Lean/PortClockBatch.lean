import PortClockSources

/-! All four post-tick physical reference indexes, with an exterior
frame and an explicit per-rebuild tariff. No monotonicity is needed:
we actually perform a new, stable timetable sort. -/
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
open PortRecordStart (Exterior Banks)
open PortScanTariff (packet)

def refill (t : Table) := reread t ;;ₚ PortRecordBank.batch

theorem Readback.done (b : Readback prior δ y w)
    (c : PortRecordBank.Frame (x.index 2) (x.index 2+24*(64*D.u.n)) w z) :
    Exterior t D.u (x.index 2) y z := by
  refine ⟨?_,?_,c.field.trans b.frame.field,c.result.trans b.frame.res⟩
  · intro i lo mid hi
    apply Eq.trans _ (b.frame.keep i lo mid hi)
    rcases hi with low|high
    · exact c.keep i (by omega)
    exact c.high i high
  intro i hi
  apply Eq.trans _ (b.frame.vals i hi)
  exact hi.elim (c.vals i) (c.values i)

theorem refillFee (t : Table) {n : Nat} (pos : 0<n) :
    (PortScanMeta.fee (64*n)+1+(72*(4*n)+35))+12*(64*n)*packet t n≤15*(64*n)*packet t n := by
  have low := Nat.mul_le_mul_left (64*n) (show 68≤packet t n by unfold packet;omega)
  rw [Nat.mul_assoc 12,Nat.mul_assoc 15]
  unfold PortScanMeta.fee
  omega

theorem Chart.batch (h : Chart prior δ y) :
    ∃ z trees, Runs D.sc D.u (refill t) y z (15*D.N*packet t D.u.n) ∧
      Exterior t D.u (x.index 2) y z ∧
      Banks z D.u.n (x.index 2) (base t D) (shifted (task prior) δ) trees ∧
      z.index 27=output t D.u ∧ z.index 30≤roles t D.u := by
  obtain ⟨w,c,d⟩ := h.reread
  have info := d.items h
  obtain ⟨z,trees,r,f,k,l⟩ :=
    PortRecordBank.batchFor (sc:=D.sc) (u:=D.u) t (shifted (task prior) δ)
      d.src.pr d.src.pc d.src.ir d.src.ic
      (by rw [d.addr];exact info.block) (by rw [d.addr];exact info.height)
  have issued := d.src.issued f.toFixed
  rw [d.alloc] at issued f k l
  rw [d.addr] at l
  refine ⟨z,trees,(c.seq r).mono (refillFee t D.positive),d.done f,
    ⟨(f.keep _ (.inl (by decide))).trans d.addr,k,issued,info.next f.toFixed,l⟩,
    (f.keep _ (.inl (by decide))).trans d.first,?_⟩
  rw [f.keep _ (.inl (by decide))]
  exact d.last

theorem refillRun (h : Chart prior δ y) (wide : 128≤header t)
    (s : Ticking prior δ y) (op : Opened prior δ) :
    ∃ z trees, Runs D.sc D.u (refill t) y z (15*D.N*packet t D.u.n) ∧
      Renew prior δ z trees ∧ pair z=pair y ∧ z.field=y.field := by
  obtain ⟨z,trees,r,frame,banks,a,b⟩ := h.batch
  have q := Protected.ofExterior wide frame
  have active := q.prepared h.arena h.active
  have g := PortScanArena.order t D.u
  have e := PortScanArena.below t D.u
  have l := h.arena.above
  have low : 128≤output t D.u := by unfold output; omega
  refine ⟨z,trees,r,⟨q.arena h.arena,q.signed h.arena h.signed,active,
    active.resident.buffer.live.factors.dim,?_,banks,a,b,?_,op,q.session h.arena s⟩,?_,frame.field⟩
  · apply Eq.trans _ h.time
    unfold price
    rw [frame.vals _ (by omega),frame.vals _ (by omega)]
  · rw [s.desk]
    exact s.armed.ready.live
  · unfold pair
    rw [frame.keep _ (by decide) (by omega) (by omega),
      frame.keep _ (by decide) (by omega) (by omega)]

#print axioms Readback.done
#print axioms refillFee
#print axioms Chart.batch
#print axioms refillRun

end PortClockShift
