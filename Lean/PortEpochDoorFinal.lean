import PortEpochDoorGather
import PortEpochDoorAwakeRun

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


theorem Children.frame {strip:List Nat}
    (d : Children x y (queueBase t u) (physical u.n) T C strip) : Frame t u x y :=
  ⟨⟨d.field,d.res,fun _ _=>congrFun d.val _⟩,fun i f l _ _=>d.same _ f (by omega)⟩

theorem Children.mask {strip:List Nat}
    (d : Children x y p N T C strip) (lo:128≤p) (a:Mask x p N u w k L) : Mask y p N u w k L := by
  intro i hi
  rw [d.same _ (by omega) (by omega)]
  exact a i hi

theorem floorCopy (h:Floor x N R V w) (far:R≤V)
    (same:∀i,R≤i→y.index i=x.index i) : Floor y N R V w := by
  refine ⟨⟨(same _ (by unfold PortOwnerView.index;omega)).trans h.start,
     fun i hi=>(same _ (by unfold atlas;omega)).trans (h.rows i hi)⟩,?_⟩
  intro j m i hi
  rw [same _ (by unfold layer;omega)]
  exact h.cells j m i hi

def readAll (t:TensorBlocks.Table) := openDoor t ;;ₚ gather

theorem readyList (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃ask:Nat→Bool,(∀j∈w.cs,ask j=true↔Child w j k) ∧
      ∃z,Runs sc u (readAll t) x z (quote (physical u.n) (w.cs.reverse.filter ask).length+
        gatherFee (physical u.n)) ∧ Frame t u x z ∧
      (∀i,i<10∨49≤i→i<queueBase t u∨queueBase t u+2*physical u.n≤i→z.index i=x.index i) ∧
      z.index 1=physical u.n ∧ z.index 42=mark u.n R ∧
      z.index 26=ownerRow R u w k ∧ z.index 41=queueBase t u ∧
      z.index 24=queueBase t u+physical u.n+(w.cs.reverse.filter ask).length ∧
      Block z.index (queueBase t u+physical u.n)
        ((w.cs.reverse.filter ask).map (priceAt (vault u.n R) f)) ∧
      Mask z (queueBase t u) (physical u.n) u w k (requestDoor old w storage k) := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  obtain ⟨y,r,e,s₁⟩:=bitmapRun a v b m pay ptr
  obtain ⟨j,p,g,q,d₁⟩:=fromBits a v b h m pay ptr e s₁
  have len:w.cs.length≤physical u.n:=b.bank.short
  have far:=b.bank.space.upper
  have same (i:Nat) (u:R≤i) := g.same i (by omega) (by omega)
  have hj:=floorCopy h (by omega) same
  have fresh :=g.frame.ready b
  obtain ⟨z,step,c⟩:=gatherRun a v fresh hj m q g.table
    ((same _ (by unfold zeroCell;omega)).trans ptr)
  have agree:issues j w (ownerRow R u w k)=issues x w (ownerRow R u w k):=by
    funext i;unfold issues
    rw [same _ (by unfold ownerRow layer;omega)]
  rw [agree] at c
  have fix (i:Nat) (hi:i<10∨49≤i) (out:i<queueBase t u∨queueBase t u+2*physical u.n≤i) :
      z.index i=x.index i:=(c.same _ hi (by omega)).trans (g.same _ hi (by omega))
  refine ⟨_,chosenBy a v b h m,z,((r.seq p).seq step).mono ?_,
    ⟨g.toSame.trans c.frame.toSame,fun i l r _ _=>fix _ l r⟩,fix,c.size,c.markAt,c.row,c.first,
      by rw [c.stop,List.length_map,ownerRow],c.data,c.mask low d₁⟩
  unfold quote fee debit ownerRow
  rw [List.length_reverse];omega

#print axioms readyList
end Awake
end Bit
end PortEpoch.Physical.Reader
