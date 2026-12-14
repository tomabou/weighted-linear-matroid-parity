import PortChartGaugeProbe

/-! Use exactly the complemented mask, two lexicographic comparisons, and the zero test of the probed field element. No query to a logical contact oracle. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Seek
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {q : Query P} {f : Nat→ParityPrice.Lex P}
variable [DecidableEq P] [Std.IsLinearOrder P]

def target := ptrs 25 26
def score := ptrs 32 33
def choose (ok miss : Cmd) :=
  equal 31 28 miss (PriceBank.lex target score
    (PriceBank.lex score target (fork (.zero (.reg 1)) miss ok) miss) miss)

variable {ok miss : Cmd}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P] in
theorem bit (h : Bank u q x) (d : Packet q x i) : x.index 31≠x.index 28 ↔ q.mask i=true := by
  rw [d.bit,h.rev,q.invert]

theorem accept (h : Bank u q x) (d : Packet q x i) (val : x.field 1=q.probe s i)
    (hit : q.hit s i=true) (go : Runs sc u ok x y k) (miss : Cmd) :
    Runs sc u (choose ok miss) x y (k+17) := by
  simp only [Query.hit,Bool.and_eq_true,decide_eq_true_eq] at hit
  have ne := (bit h d).mpr hit.1.1
  have cmp : PriceBank.read x target=PriceBank.read x score := h.target.trans (hit.1.2.trans d.score.symm)
  have le : PriceBank.read x target≤PriceBank.read x score := by rw [cmp];grind
  have ge : PriceBank.read x score≤PriceBank.read x target := by rw [cmp];grind
  have nz : ¬test x (.zero (.reg 1)) := by change x.field 1≠0;rw [val];exact hit.2
  exact Runs.ne ne (PriceBank.yes le (R:=miss)
    (PriceBank.yes ge (R:=miss) (Runs.no nz go miss))) miss

theorem decline (h : Bank u q x) (d : Packet q x i) (val : x.field 1=q.probe s i)
    (bad : ¬q.hit s i=true) (go : Runs sc u miss x y k) (ok : Cmd) :
    Runs sc u (choose ok miss) x y (k+17) := by
  unfold choose
  by_cases off : x.index 31=x.index 28
  · exact (Runs.eq off go _).mono (by omega)
  have inside := (bit h d).mp off
  by_cases le : PriceBank.read x target≤PriceBank.read x score
  · by_cases ge : PriceBank.read x score≤PriceBank.read x target
    · have eq : PriceBank.read x target=PriceBank.read x score := by grind
      have same := h.target.symm.trans (eq.trans d.score)
      have zero : test x (.zero (.reg 1)) := by
        change x.field 1=0
        rw [val]
        exact Classical.byContradiction (fun nz=>bad (by simp [Query.hit,inside,same,nz]))
      exact (Runs.ne off (PriceBank.yes le (PriceBank.yes ge (Runs.yes zero go ok)
        (R:=miss)) (R:=miss)) miss).mono (by omega)
    exact (Runs.ne off (PriceBank.yes le (PriceBank.no ge go
      (L:=fork (.zero (.reg 1)) miss ok)) (R:=miss)) miss).mono (by omega)
  exact (Runs.ne off (PriceBank.no le go
    (L:=PriceBank.lex score target (fork (.zero (.reg 1)) miss ok) miss)) miss).mono (by omega)

#print axioms accept
#print axioms decline
end Seek
end PortGauge

