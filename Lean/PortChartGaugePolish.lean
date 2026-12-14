import PortChartGaugePaid
import PortTwinBody

/-! Normalize once at a gate by two ordinary rank-one packets, using the latest matrix for each reciprocal. The deleted coefficient is literally zero, not inferred from the price. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

def filter (g : Gate Nat) (col : Bool) (i : Nat) :=
  if col then !(decide (useC g i)) else !(decide (useR g i))

def spare (g : Gate Nat) (col : Bool) := if col then g.col else g.row

theorem mask (g : Gate Nat) (col : Bool) (i : Nat) :
    flags (filter g col) col i=if i=spare g col then !col else !(g.mark i) := by
  cases col <;> simp only [flags,filter,spare,useR,useC,Bool.false_eq_true,↓reduceIte] <;> grind

variable [Field F]
def packet (A : Nat→Nat→F) (g : Gate Nat) (col : Bool) :=
  PortGauge.edit A (filter g col) col g.row g.col

def part (A : Nat→Nat→F) (g : Gate Nat) := rows A g.row (coeffR A g)

theorem line (A : Nat→Nat→F) (g : Gate Nat) (i : Nat) :
    part A g g.row i=A g.row i := by
  rw [part,rows,ParityPeelPass.row_zero];grind

theorem first (A : Nat→Nat→F) (g : Gate Nat) :
    FiveStore.dense A (packet A g false)=part A g := by
  funext i j
  by_cases h : useR g i <;>
    simp only [part,rows,coeffR,packet,FiveStore.dense,PortGauge.edit,
      StencilGaugePair.left,StencilGaugePair.right,StencilGaugeLane.flags,
      StencilClipGate.mask,StencilPivotScalar.raw,filter,h,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,
      decide_true,decide_false,↓reduceIte,Field.div_eq_mul_inv] <;> grind

theorem second (A : Nat→Nat→F) (g : Gate Nat) :
    FiveStore.dense (part A g) (packet (part A g) g true)=ParityPeelPass.fix A g := by
  funext i j
  change _ = cols (part A g) g.col (coeffC A g) i j
  by_cases h : useC g j <;>
    simp only [cols,coeffC,packet,FiveStore.dense,PortGauge.edit,
      StencilGaugePair.left,StencilGaugePair.right,StencilGaugeLane.flags,
      StencilClipGate.mask,StencilPivotScalar.raw,filter,h,line,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,
      decide_true,decide_false,↓reduceIte,Field.div_eq_mul_inv] <;> grind

#print axioms mask
#print axioms first
#print axioms second
end Polish
end PortGauge
