import PortRosterLaunch
import PortLaunchRecordABI
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The sorted launch, persistent slot classes, immediate scan records,
and even-endpoint slot map coexist. The first scan is charged once. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

open PortLaunch (Sorted)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {L : Labels}

def populate (t : Table) := Merge.cmd t ;;ₚ PortLaunch.Records.cmd

structure Loaded (t : Table) (D : Job F P) (L : Labels) (y : Ctrl F P) : Prop
    extends PortLaunch.Records.Indexed t D y where
  layout : Layout t D.u y
  tracks : Tracks t D.u L y
  encoded : Encoded t D.u (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) y
  active : Shows D.N (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) false
    (phase2 D.u D.d).B (phase2 D.u D.d).N
  selected : Shows D.N (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) true [] []

theorem populateRun (ht : D.header=header t) (h : Sorted t D x) (track : Tracks t D.u L x) :
    ∃ y, Runs D.sc D.u (populate t) x y (9098*D.u.n) ∧ Loaded t D L y ∧
      (∀ i, extent t D.u+D.N≤i → y.index i=x.index i) ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨w,p,a,_,e,k⟩ := launchRun ht h
  obtain ⟨y,q,r,g⟩ := PortLaunch.Records.writeAll k
  have := D.positive
  have := bounds t D.u
  have line : PortLaunch.Records.base t D+D.N≤extent t D.u := by
    unfold PortLaunch.Records.base extent positions Job.N;omega
  have fixed (i : Nat) (hi : extent t D.u≤i) : y.index i=w.index i :=
    r.ix _ (by omega) (by omega)
  have m : Tracks t D.u L y := by
    have low := PortChart.Replay.flagHigh t D.u.n
    have cap : flags t D.u.n+count D.u=queueBase t D.u := rfl
    have edge : positions t D.u=queueBase t D.u+2*D.N := rfl
    apply (a.frame.tracks track).move <;> intro i hi
    · exact r.ix _ (by omega) (by unfold PortLaunch.Records.base;omega)
    exact r.ix _ (by omega) (by unfold PortLaunch.Records.base;omega)
  have d : ((phase2 D.u D.d).B++(phase2 D.u D.d).N).Nodup :=
    (PortLaunch.partition D).nodup_iff.mp List.nodup_range
  refine ⟨y,(p.seq q).mono ?_,⟨g,atLaunch ht g.fresh g.archive.metadata,m,?_,?_,empty _ _ _⟩,?_,
    r.field.trans a.field,r.result.trans a.res⟩
  · unfold PortLaunch.Records.fee Job.N;omega
  · intro i hi;exact (fixed _ (by omega)).trans (e i hi)
  · exact full _ (fun i hi hj => (List.nodup_append.mp d).2.2 i hi i hj rfl)
  intro i hi
  exact (fixed _ (by omega)).trans (a.keep i (by omega) (.inr hi))

namespace Loaded
open PortPrefix PortBill PortLaunch
variable {c : Nat}

theorem pay (h : Loaded t D L y) (cap : 256≤c) (deg R : Nat) :
    16384*D.u.n ≤ PortBill.cost (diff (spent D.u.n h.toSorted.log) (spent D.u.n (initialLog D)))
      (PortFuel.prices D.u.n c deg R) := by
  rw [Sorted.log,PortOuterDebit.debit,PortFuel.scale]
  have high : 256≤PortAdaptive.factor c deg D.u.n :=
    Nat.le_trans cap (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have width := Nat.le_mul_of_pos_right (PortBill.physical D.u.n+FiveScan.reads h.toSorted.sample.shot.task)
    (FiveBound.width_pos D.positive)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  simp only [PortBill.cost,PhaseMachine.Bill.price,rent,Nat.zero_mul,Nat.add_zero]
  unfold PortBill.physical at *
  omega

end Loaded
#print axioms populateRun
#print axioms Loaded.pay
end PortRoster
