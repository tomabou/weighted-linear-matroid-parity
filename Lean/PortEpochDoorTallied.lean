import PortEpochDoorAwake
import PortEpochDoorStream
import PortEpochDoorLabels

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

open PortOwnerView (AwakeView)
namespace Awake

theorem talliedAt (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (pin : Pins (mark u.n R) (physical u.n) C y) (hC:vault u.n R≤C)
    (keep : ∀i,vault u.n R≤i→y.index i=x.index i)
    (ptr : y.index 35=vault u.n R + 8*physical u.n) :
    Tallied y (queueBase t u+physical u.n) (physical u.n) w (issues x w C) w.cs.reverse (vault u.n R) f := by
  intro i lt
  let j := w.cs.reverse[i]
  have mj : j∈w.cs:=List.mem_reverse.mp (List.getElem_mem lt)
  let l := priceAt (vault u.n R) f j
  let p := queueBase t u+physical u.n
  let N :=physical u.n
  let D := mark u.n R
  have limits:=boundOf a v b mj
  have n₁:=limits.low
  obtain ⟨_,_,_,pr⟩:=extentBound b.plan.space b.plan.arena
  have v₀ : p+N≤vault u.n R:=by
    have top:=b.bank.space.upper
    unfold p N;omega
  have pool : p+N≤slot D (w.link j).1:=by unfold slot D mark p N;omega
  obtain ⟨ls,_,_,_⟩:=b.bank.interval mj
  have ll : vault u.n R≤l:=ls
  have data:=b.bank.data j mj
  have cost : y.index (y.index 35+4*i)=l:=by
    rw [ptr,keep _ (by omega)]
    exact (b.bank.address i lt).price
  have first : y.index l=(w.link j).1:=(keep _ ll).trans data.first
  have second : y.index (l+1)=(w.link j).2:=(keep _ (by omega)).trans data.second
  have gate : y.index (l+5)=slot D (w.link j).1:=(keep _ (by omega)).trans data.vertex

  have P₀ : p+N≤y.index 35+4*i:=by rw [ptr];omega
  refine ⟨⟨P₀,l,slot D (w.link j).1,C+(w.link j).1,by omega,pool,by omega,cost,first,second,gate,
      pin _ n₁,?_⟩,cost⟩
  rw [keep _ (by omega),issues,decide_eq_true_eq]

theorem firstLabelRun (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (entry:x.index 42=mark u.n R)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u firstLabel x y (97*physical u.n+30) ∧ Quiet x y 10 35 ∧
      y.index 26=ownerRow R u w k ∧ y.index 28=ownerRow R u w k := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  have age:=b.bank.space.upper
  have top : 128≤R:=by omega
  have small:=(boundOf a v b m).low
  obtain ⟨l,_,r,_⟩:=b.bank.interval m
  let y:=setI x 10 0
  have e : Quiet x y 10 35:=⟨rfl,rfl,rfl,fun _ _=>set_ne _ _ (by omega)⟩
  have slot:=b.bank.data k m
  have data:=slot.move (y:=y) (fun _ _ _=>e.same _ (by omega)) (fun _ _ _=>e.same _ (by omega)) rfl
  obtain ⟨z,p,c,g,_,_⟩:=releaseCore sc u (x:=y) b.plan.size entry rfl top
    ((e.same _ (by unfold zeroCell;omega)).trans ptr) data (by omega) (by omega) small
  have all : Quiet x z 10 35 := e.trans ⟨c.vals,c.field,c.res,fun _ _=>c.same _ (by omega)⟩
  obtain ⟨j,lift,ci,addr⟩:=zoomRun sc u ((all.same _ (by decide)).trans b.plan.size)
    ((all.same _ (by decide)).trans entry) g small top (by omega : R≤vault u.n R)
    ((all.same _ (by unfold PortOwnerView.index;omega)).trans h.start)
    ((all.same _ (by unfold atlas;omega)).trans (h.rows _ small))
  have keep:Quiet x j 10 35:=all.trans ⟨ci.vals,ci.field,ci.res,fun _ _=>ci.same _ (by omega)⟩
  refine ⟨_,((straight sc u x [.lit 10 0]).seq (p.seq
    (lift.seq (straight sc u j [.mov 28 26])))).mono ?_,keep.trans (qblock sc j _ (by decide)),addr,addr⟩
  simp only [List.length_cons,List.length_nil];omega


#print axioms talliedAt
#print axioms firstLabelRun
end Awake
end Bit
end PortEpoch.Physical.Reader
