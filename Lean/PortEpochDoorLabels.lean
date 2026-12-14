import PortEpochDoorRelease
import PortEpochDoorResult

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


def firstLabel := block [.lit 10 0] ;;ₚ root ;;ₚ zoom ;;ₚ block [.mov 28 26]

theorem firstLabelRun (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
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

def alignStrip := atStep 35 42 42 ;;ₚ block [.mov 46 35,.inc 46,.get 46 46,.get 35 35] ;;ₚ
  atStep 35 35 8 ;;ₚ atStep 24 47 1

theorem alignRun (sc:Scalars P) (u:Input F P)
    (sz:x.index 1=physical u.n) (start:x.index 42=mark u.n R)
    (pr:x.index 47=p) (hi:128≤R) (reg:Registry x (physical u.n) R V n) :
    ∃ y,Runs sc u alignStrip x y (60*physical u.n+14) ∧
      Quiet x y 11 47 ∧ y.index 35=V+8*physical u.n ∧
      y.index 46=V+8*physical u.n+4*n ∧ y.index 24=p+physical u.n ∧
      y.index 28=x.index 28 ∧ y.index 42=x.index 42 := by
  obtain ⟨z,r,e⟩:=atRun sc u x 35 42 42 (by decide) (by decide)
  have base:z.index 35=rootCell R (physical u.n):=by rw [e.sum,start,sz,rootCell,mark];omega
  have low:128≤rootCell R (physical u.n):=by unfold rootCell;omega
  let v:=after sc z [.mov 46 35,.inc 46,.get 46 46,.get 35 35]
  have vz:Quiet z v 35 47:=qblock sc z _ (by decide)
  have link : (setI (setI z 46 (z.index 35)) 46 (z.index 35+1)).index (z.index 35+1)
      =V+8*physical u.n+4*n:=by
    rw [base,set_ne _ _ (by omega),set_ne _ _ (by omega),e.fix _ (by omega) (by omega),reg.endAt]
  have head : v.index 35=V:=by
    unfold v;simp only [after,act]
    simp only [set_eq,set_ne _ _ (by decide : 35≠46)]
    rw [base]
    repeat rw [set_ne _ _ (by omega)]
    rw [e.fix _ (by omega) (by omega),reg.base]
  have last : v.index 46=V+8*physical u.n+4*n:=link
  have pos:v.index 1=physical u.n:=(vz.same _ (by decide)).trans ((e.fix _ (by decide) (by decide)).trans sz)
  have hi42:v.index 42=x.index 42:=by
    unfold v;simp only [after,act];repeat rw [set_ne _ _ (by decide)]
    exact e.fix _ (by decide) (by decide)
  obtain ⟨w,a,b⟩:=atRun sc u v 35 35 8 (by decide) (by decide)
  obtain ⟨y,m,q⟩:=atRun sc u w 24 47 1 (by decide) (by decide)
  have w1:= (b.fix 1 (by decide) (by decide)).trans pos
  rw [pos] at a
  rw [w1] at m
  rw [sz] at r
  have fix (i:Nat) (l:i<11∨47≤i∨i=28):y.index i=x.index i:=by
    rw [q.fix _ (by omega) (by omega),b.fix _ (by omega) (by omega),
      vz.same _ (by omega),e.fix _ (by omega) (by omega)]
  refine ⟨_,(r.seq ((straight sc u z [.mov 46 35,.inc 46,.get 46 46,.get 35 35]).seq
    (a.seq m))).mono ?_,⟨q.val.trans (b.val.trans (vz.vals.trans e.val)),
      q.field.trans (b.field.trans (vz.field.trans e.field)),
      q.res.trans (b.res.trans (vz.res.trans e.res)),fun i l=>fix i (by omega)⟩,?_,?_,?_,fix 28 (by decide),?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  · rw [q.fix _ (by decide) (by decide),b.sum,head,pos,Nat.mul_comm]
  · rw [q.fix _ (by decide) (by decide),b.fix _ (by decide) (by decide),last]
  · rw [q.sum,w1,Nat.mul_one,b.fix _ (by decide) (by decide),vz.same _ (by decide),
      e.fix _ (by decide) (by decide),pr]
  rw [q.fix _ (by decide) (by decide),b.fix _ (by decide) (by decide),hi42]

#print axioms alignRun
#print axioms firstLabelRun
end Bit
end PortEpoch.Physical.Reader
