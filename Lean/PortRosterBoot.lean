import PortRosterPC
import PortFreshLaunch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One concrete launch image. The allocator and indexed immediate records
live in genuinely disjoint banks. No oracle is required to re-supply the
free queue, the active roster, or the launch matrix after record loading. -/
namespace PortRosterBoot
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

open PortLaunch (Sorted)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {L : Labels}


open PortRoster (Loaded Layout Shows initial)
open PortRosterPC (original)
open PortFreshBank (Opened)

def code (t : Table) := PortFreshBank.boot t ;;ₚ PortLaunch.Records.cmd

structure Initialized (t : Table) (D : Job F P) (z : Ctrl F P) : Prop
    extends Loaded t D (original D) z where
  opened : Opened t D z

theorem record (ht : D.header=header t) (o : Opened t D x)
    (r : PortLaunch.Records.Frame (PortLaunch.Records.base t D) D.N x y)
    (ld : PortLaunch.Records.Loaded (PortLaunch.Records.base t D) D.N y) :
    Initialized t D y ∧
      (∀ i, PortFreshBank.base t D.u≤i → y.index i=x.index i) := by
  have g := r.sorted o.sorted
  have := PortRoster.bounds t D.u
  have line : PortLaunch.Records.base t D+D.N≤extent t D.u := by
    unfold PortLaunch.Records.base extent positions Job.N;omega
  have fixed (i : Nat) (hi : extent t D.u≤i) : y.index i=x.index i :=
    r.ix _ (by omega) (by omega)
  have free (i : Nat) (hi : PortFreshBank.base t D.u≤i) : y.index i=x.index i :=
    fixed _ (by unfold PortFreshBank.base at hi;omega)
  have m : Tracks t D.u (original D) y := by
    have low := PortChart.Replay.flagHigh t D.u.n
    have cap : flags t D.u.n+count D.u=queueBase t D.u := rfl
    have edge : positions t D.u=queueBase t D.u+2*D.N := rfl
    apply o.chart.banks.tracked.move <;> intro i hi
    · exact r.ix _ (by omega) (by unfold PortLaunch.Records.base;omega)
    exact r.ix _ (by omega) (by unfold PortLaunch.Records.base;omega)
  have d : ((phase2 D.u D.d).B++(phase2 D.u D.d).N).Nodup :=
    (PortLaunch.partition D).nodup_iff.mp List.nodup_range
  have saved := o.loaded.stored.keep (y:=y) (fun i hi _=>free i hi)
  have axes : (PortLaunch.desk D.u D.sc t x).shelf.axes =
      (PortLaunch.desk D.u D.sc t y).shelf.axes := by rw [o.sorted.panel,g.panel]
  rw [axes] at saved
  have hi := PortFreshBank.firstRoom ht g.archive.metadata g.fresh.live.dim g.fresh.base
  have enc : PortRoster.Encoded t D.u (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) y :=
    fun i h => (fixed _ (by omega)).trans (o.chart.data i h)
  have a : Loaded t D (original D) y :=
    ⟨⟨g,ld⟩,hi.toLayout,m,enc,PortRoster.full _
      (fun i b c => (List.nodup_append.mp d).2.2 i b i c rfl),PortRoster.empty _ _ _⟩
  refine ⟨⟨a,g,⟨⟨m,g.archive.metadata,Nat.le_trans (Nat.le_add_right _ _) hi.room⟩,
    g.start.buffer,?_,g.empty,hi.toLayout,enc,PortFreshBank.supply g⟩,
    hi,saved,PortFreshBank.startStock g⟩,free⟩
  rfl

theorem run (pc : Nat) (ht : D.header=header t) (h : Sorted t D x)
    (p : Tracks t D.u (original D) x) :
    ∃ y, Runs D.sc D.u (code t) x y (13642*D.u.n) ∧ Initialized t D (jump y pc) := by
  obtain ⟨w,b,o⟩ := PortFreshBank.bootRun ht h p
  obtain ⟨y,q,r,g⟩ := PortLaunch.Records.writeAll o.sorted
  have := D.positive
  refine ⟨y,(b.seq q).mono ?_,(record ht o (y:=jump y pc) ⟨r.ix,r.val,r.field,r.result⟩
    ⟨g.loaded.base,g.loaded.kind,g.loaded.name,g.loaded.main,g.loaded.aux⟩).1⟩
  unfold PortLaunch.Records.fee Job.N
  omega

namespace Initialized
open PortPrefix PortBill PortLaunch
variable {c : Nat}

theorem pay (h : Initialized t D y) (cap : 320≤c) (deg R : Nat) :
    20480*D.u.n ≤ PortBill.cost (diff (spent D.u.n h.toSorted.log) (spent D.u.n (initialLog D)))
      (PortFuel.prices D.u.n c deg R) := by
  rw [Sorted.log,PortOuterDebit.debit,PortFuel.scale]
  have high : 320≤PortAdaptive.factor c deg D.u.n :=
    Nat.le_trans cap (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have width := Nat.le_mul_of_pos_right (PortBill.physical D.u.n+FiveScan.reads h.toSorted.sample.shot.task)
    (FiveBound.width_pos D.positive)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  simp only [PortBill.cost,PhaseMachine.Bill.price,rent,Nat.zero_mul,Nat.add_zero]
  unfold PortBill.physical at *
  omega

end Initialized
#print axioms record
#print axioms run
#print axioms Initialized.pay
end PortRosterBoot
