import PortEpochDoorWalk
/-! Every branch bit in the loop is an actual address-table test.
A compromised descriptor cannot be supplied as a logical parameter:
all addresses are derived from the physical winning key. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}


def issues (x:Ctrl F P) (w:Books P) (C j:Nat) : Bool :=
  decide (x.index (C+(w.link j).1)=1+(w.link j).1 ∨ x.index (C+(w.link j).1)=1+(w.link j).2)

theorem chosenBy (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w) (m:k∈w.cs) :
    ∀j∈w.cs,issues x w (layer (vault u.n R) (physical u.n) (w.link k).1) j=true ↔ Child w j k := by
  intro j mj
  rw [issues,decide_eq_true_eq]
  exact h.child (shellOf a) m mj (boundOf a v b mj).low

theorem cardsAt (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (pin : Pins (mark u.n R) (physical u.n) C y) (hC:vault u.n R≤C)
    (keep : ∀i,vault u.n R≤i→y.index i=x.index i)
    (ptr : y.index 35=vault u.n R + 8*physical u.n) :
    Tagged y (queueBase t u) (2*grand u) (physical u.n) w (issues x w C) w.cs.reverse := by
  intro i lt
  let j := w.cs.reverse[i]
  have mj : j∈w.cs:=List.mem_reverse.mp (List.getElem_mem lt)
  let l := priceAt (vault u.n R) f j
  let mask := masks (vault u.n R) (physical u.n) (f j)
  let p := queueBase t u
  let N :=physical u.n
  let D := mark u.n R
  have limits:=boundOf a v b mj
  have n₀:=limits.left
  have n₁:=limits.low
  obtain ⟨_,_,_,pr⟩:=extentBound b.plan.space b.plan.arena
  have v₀ : p+N≤vault u.n R:=by
    have top:=b.bank.space.upper
    unfold p N;omega
  have pool : p+N≤slot D (w.link j).1:=by unfold slot D mark p N;omega
  obtain ⟨ls,_,lm,_⟩:=b.bank.interval mj
  have ll : vault u.n R≤l:=ls
  have mm : vault u.n R≤mask:=by unfold mask;omega
  have data:=b.bank.data j mj
  have cost : y.index (y.index 35+4*i)=l:=by
    rw [ptr,keep _ (by omega)]
    exact (b.bank.address i lt).price
  have first : y.index l=(w.link j).1:=(keep _ ll).trans data.first
  have second : y.index (l+1)=(w.link j).2:=(keep _ (by omega)).trans data.second
  have here : y.index (l+3)=mask:=(keep _ (by omega)).trans data.mask
  have gate : y.index (l+5)=slot D (w.link j).1:=(keep _ (by omega)).trans data.vertex
  have flags : ∀i,i<2*grand u→y.index (mask+i)=(w.sets j i).toNat := by
    intro k small
    rw [keep _ (by omega)]
    exact data.bits _ (by omega)
  have P₀ : p+N≤y.index 35+4*i:=by rw [ptr];omega
  have count : 2*grand u≤N:=by unfold N;omega
  change Tag y p (2*grand u) N w (issues x w C) j _
  refine ⟨limits,⟨by omega,l,mask,by omega,by omega,cost,first,second,here,flags⟩,
    ⟨P₀,l,slot D (w.link j).1,C+(w.link j).1,by omega,pool,by omega,cost,first,second,gate,
      pin _ n₁,?_⟩,
    P₀,l,mask,by omega,by omega,cost,first,second,here,flags⟩
  rw [keep _ (by omega),issues,decide_eq_true_eq]

#print axioms cardsAt
end Bit
end PortEpoch.Physical.Reader
