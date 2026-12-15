import PortChartGaugePayment

/-! An outer WHILE loop over stored cards accumulates every requested depth. The physical card order only has to be a permutation of the current odd-set identifiers. -/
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
namespace Cache
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (value)
open ParityPrice (Lex)
variable {S D L : Nat} {init on : Bool}
open PortChart.Exit (Books)
open ParityShieldPort (depth)
variable {w : Books P} {ks : List Nat} {m g h₀ : Nat→Lex P}

def sum := loop (.le 18 12) pay
def total (N L : Nat) := L*(amount N+2)+1

variable [IntModule P]

theorem sameDepth (w : Books P) (a : ks.Perm ys) (i : Nat) :
    depth w.sets w.q ks i=depth w.sets w.q ys i := by
  induction a with
  | nil => rfl
  | cons k a ih => rw [depth,depth,ih]
  | swap j k xs => simp only [depth];grind only
  | trans _ _ i j => exact i.trans j

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P]

theorem sumRun (sc : Scalars P) (u : Input F P)
    (a : Entry x N S J (J+7*ks.length))
    (c : Ledger x N S w J ks) (base : Stored x N S g m) :
    ∃ y,Runs sc u sum x y (total N ks.length) ∧ Frame x y S N ∧
      Stored y N S g (fun i=>m i+depth w.sets w.q ks i) := by
  induction ks generalizing J x m with
  | nil =>
    have stop : test x (.le 18 12) := by rw [test,a.last,a.start];simp
    refine ⟨x,(Runs.stop sc u stop pay).mono (by unfold total;omega),Frame.refl _,?_⟩
    have same : (fun i=>m i+depth w.sets w.q [] i)=m := by funext i;rw [depth];grind only
    rw [same];exact base
  | cons k ks ih =>
    have start : ¬test x (.le 18 12) := by rw [test,a.last,a.start,List.length_cons];omega
    obtain ⟨v,p,f,h,z⟩ := payRun sc u a c.1 base
    rw [List.length_cons,show J+7*(ks.length+1)=J+7+7*ks.length by omega] at h
    obtain ⟨y,q,d,b⟩ := ih h (f.ledger c.2) z
    have eq : (fun i=>m i+depth w.sets w.q (k::ks) i)=
        fun i=>bump w k m i+depth w.sets w.q ks i := by
      funext i;rw [depth,bump];grind only
    rw [eq]
    exact ⟨y,(Runs.again start p q).mono (by unfold total;rw [List.length_cons,Nat.succ_mul];omega),
      f.trans d,b⟩

#print axioms sumRun
end Cache
end PortGauge

