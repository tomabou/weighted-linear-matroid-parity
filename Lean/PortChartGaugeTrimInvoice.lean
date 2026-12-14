import PortChartGaugeTrimResume

/-! All non-edit work of the post-replay suffix is paid by one fixed multiple of N²w. Both cleanup sweeps and the final gauge consume one shared linear rank credit, including actual rotations. -/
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
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

open Device (charge quota required)
theorem chargeSum (a : Recipe .rect (2*l) (4*l+1)) (n c deg i j k q : Nat) :
    charge a n c deg (i+k) (j+q) = charge a n c deg i j + charge a n c deg k q := by
  rw [Device.rate,Device.rate,Device.rate,Nat.add_mul i,Nat.add_mul j]
  simp only [Nat.mul_add]
  omega

theorem peelPaid (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : quota a≤c₀) (deg j : Nat) :
    Polish.halfFee a n j≤charge a n c₀ deg 1 j := by
  have p := Device.pay a hn (c₀:=required a) (by unfold Device.required;omega) deg j
  change _ ≤ charge a n (required a) deg 1 j at p
  rw [Device.rate] at p
  rw [Device.rate]
  rw [Nat.one_mul] at p ⊢
  let t := physical n*width n+j*((physical n)^2+StencilRepeat.fee a (physical n))
  have pos : 64≤physical n := by unfold physical;omega
  have room : physical n ≤ t := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn)) (Nat.le_add_right _ _)
  have a1 := Nat.mul_le_mul_right ((n.log2+1)^deg) hc
  rw [quota,Nat.add_mul] at a1
  have z : 64≤64*(n.log2+1)^deg := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have m : PortAdaptive.factor (required a) deg n+64≤PortAdaptive.factor c₀ deg n := by
    unfold PortAdaptive.factor;omega
  have q := Nat.mul_le_mul_right t m
  rw [Nat.add_mul] at q
  unfold Polish.halfFee Polish.prepFee Deck.steerFee
  unfold t at *
  omega

theorem batchPaid (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : quota a≤c₀) (deg i j : Nat) (bounded : i=0→j=0) :
    Polish.amount a n i j≤charge a n c₀ deg (2*i) j+10*i := by
  induction i generalizing j with
  | zero=>
    have none:=bounded rfl
    simp only [none,Polish.amount,PortTwin.expense,Nat.zero_mul,Nat.add_zero]
    omega
  | succ i ih=>
    have left := ih 0 (by simp)
    have p := peelPaid a hn hc deg j
    have q := peelPaid a hn hc deg 0
    have eq := Polish.amount_one a n j 0
    have both := chargeSum a n c₀ deg 1 j 1 0
    have add := Polish.amount_add a n i 1 0 j
    have split := chargeSum a n c₀ deg (2*i) 0 2 j
    simp only [Nat.zero_add,Nat.add_zero] at eq both add split
    change charge a n c₀ deg 2 j=_ at both
    rw [Nat.mul_succ 2 i,split,add]
    omega

def squareFee (t : Table) (n : Nat) :=
  (StencilPivotBuild.price t+3000)*(physical n*(physical n*width n))

theorem basePaid (t : Table) (n g i : Nat) (hn : 0<n) (hg : g≤physical n)
    (hi : i≤physical n) :
    Polish.pivotFee t n g + 2*Polish.startFee n+10*i+2+1630*physical n*physical n ≤
      squareFee t n := by
  have positive : 0<physical n := by unfold physical;omega
  have ln := Nat.le_mul_of_pos_right (physical n) positive
  have r := Nat.mul_le_mul_left (physical n)
    (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn))
  unfold Polish.pivotFee Reroll.amount Reroll.cost Polish.labelFee Polish.locateFee
    Polish.startFee Reroll.seekFee Deck.steerFee squareFee
  rw [Nat.add_mul (StencilPivotBuild.price t),Nat.add_mul (StencilPivotBuild.price t)]
  simp only [Nat.mul_assoc]
  omega

theorem termPaid (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : quota a≤c₀) (g deg old new j k : Nat) (hg : g≤physical n)
    (few : 2*(old+new)≤physical n) (steps : (j+k)*width n≤2*old+5*new) :
    resumeFee a n g c₀ deg old new j k≤squareFee a.tab n+
      charge a n c₀ deg (2*old+5*new) (j+k) := by
  have b := basePaid a.tab n g (old+2*new) hn hg (by omega)
  have bound : old+2*new=0→j=0 := by
    have p := Nat.le_mul_of_pos_right (j+k) (FiveBound.width_pos hn)
    omega
  have q := batchPaid a hn hc deg (old+2*new) j bound
  have z := chargeSum a n c₀ deg (2*(old+2*new)) j new k
  rw [show 2*(old+2*new)+new=2*old+5*new by omega] at z
  rw [z]
  unfold resumeFee normalFee Polish.fee gaugeFee
  omega


def passFee (a : Recipe .rect (2*l) (4*l+1)) (n c deg : Nat) :=
  squareFee a.tab n+charge a n c deg (3*physical n) ((3*physical n)/width n)

theorem paid (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : quota a≤c₀) (g deg old new j k : Nat) (hg : g≤physical n)
    (few : 2*(old+new)≤physical n) (steps : (j+k)*width n≤2*old+5*new) :
    resumeFee a n g c₀ deg old new j k≤passFee a n c₀ deg := by
  refine Nat.le_trans (termPaid a hn hc g deg old new j k hg few steps) ?_
  have i : 2*old+5*new≤3*physical n := by omega
  have r := (Nat.le_div_iff_mul_le (FiveBound.width_pos hn)).mpr (Nat.le_trans steps i)
  unfold passFee
  rw [Device.rate,Device.rate]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ i) (Nat.mul_le_mul_right _ r))) _

#print axioms termPaid
#print axioms paid
end Trim
end PortGauge
