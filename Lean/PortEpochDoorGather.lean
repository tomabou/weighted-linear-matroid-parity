import PortEpochDoorAssign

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


def endStrip := block [.mov 26 28,.mov 41 47]
def gather := line ;;ₚ pickAll ;;ₚ clear ;;ₚ endStrip
def gatherFee (N:Nat) := 500*N+130

structure Children (x y:Ctrl F P) (p N T C:Nat) (strip:List Nat) : Prop where
  val:y.value=x.value
  field:y.field=x.field
  res:y.result=x.result
  same:∀i,i<10∨49≤i→i<p+N∨p+2*N≤i→y.index i=x.index i
  size:y.index 1=N
  table:y.index 47=p
  first:y.index 41=p
  markAt:y.index 42=T
  row:y.index 26=C
  count:strip.length≤N
  stop:y.index 24=p+N+strip.length
  data:Block y.index (p+N) strip

theorem gatherRun (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (entry:x.index 42=mark u.n R) (out:x.index 47=queueBase t u)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u gather x y (gatherFee (physical u.n)) ∧
      Children x y (queueBase t u) (physical u.n) (mark u.n R) (ownerRow R u w k)
        ((w.cs.reverse.filter (issues x w (ownerRow R u w k))).map (priceAt (vault u.n R) f)) := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  have high : 128≤R:=by omega
  have age:=b.bank.space.upper
  have press : 128≤mark u.n R:=by unfold mark;omega
  have far : mark u.n R+2*physical u.n≤vault u.n R:=by unfold mark;omega
  have outside : queueBase t u+2*physical u.n≤mark u.n R:=by unfold mark;omega
  have len : w.cs.reverse.length≤physical u.n:=by rw [List.length_reverse]; exact b.bank.short
  obtain ⟨j,r,e⟩:=assign a v b h m entry out ptr
  have chart:=talliedAt a v b e.pins (layer.low _ _ _)
    (fun i l=>e.fix i (by omega) (fun _ _=>by unfold lane slot;omega)) e.start
  have dim : j.index 1=physical u.n:=(e.fix _ (by decide)
    (fun _ _=>by unfold lane slot;omega)).trans b.plan.size
  have pos:=e.addr
  obtain ⟨q,s,g⟩:=pickAllRun sc u (by omega) chart (by omega) (by omega)
    (by rw [e.start,e.stop,List.length_reverse])
  let strip:=(w.cs.reverse.filter (issues x w (ownerRow R u w k))).map (priceAt (vault u.n R) f)
  have bound : strip.length≤physical u.n:=by
    unfold strip;rw [List.length_map];exact Nat.le_trans (List.length_filter_le ..) len
  have next : q.index 24=queueBase t u+physical u.n+strip.length:=by rw [g.next,pos]
  have back := (g.keep 42 (by decide) (by omega)).trans e.src
  obtain ⟨z,l,wire,done⟩:=clearRun sc u press ((g.keep 1 (by decide) (by omega)).trans dim) back
  let y:=after sc z [.mov 26 28,.mov 41 47]
  have ret:Quiet z y 26 42:=qblock sc z _ (by decide)
  have same (i:Nat) (fi:i<10∨49≤i)
      (dist:i<queueBase t u+physical u.n∨queueBase t u+2*physical u.n≤i) :
      y.index i=x.index i:=by
    rw [ret.same _ (by omega)]
    by_cases eq:∃j,j<physical u.n ∧ i=lane (mark u.n R) j
    · obtain ⟨j,hj,rfl⟩:=eq
      rw [done _ hj,lane,b.plan.dir.slots.name _ hj,Nat.add_comm]
    have f : ∀j,j<physical u.n→i≠lane (mark u.n R) j:=fun j l e=>eq ⟨j,l,e⟩
    rw [wire.fix _ (by omega) f,g.keep _ (by omega) (by omega),e.fix _ (by omega) f]
  have table : z.index 47=queueBase t u:=by
    rw [wire.stable _ (by decide) (by omega),g.keep _ (by decide) (by omega),
      e.fix _ (by decide) (fun _ _=>by unfold lane slot;omega),out]
  have row : z.index 28=ownerRow R u w k:=by
    rw [wire.stable _ (by decide) (by omega)]
    exact (g.keep _ (by decide) (by omega)).trans e.row
  have buf : Block q.index (queueBase t u+physical u.n) strip:=by rw [←pos];exact g.data
  refine ⟨_,(r.seq (s.seq (l.seq (straight sc u z [.mov 26 28,.mov 41 47])))).mono ?_,
    ret.vals.trans (wire.val.trans (g.val.trans e.val)),
    ret.field.trans (wire.field.trans (g.field.trans e.field)),
    ret.res.trans (wire.res.trans (g.res.trans e.res)),same,(same _ (by decide) (by omega)).trans b.plan.size,
    (ret.same _ (by decide)).trans table,table,
    (ret.same _ (by decide)).trans ((wire.stable _ (by decide) (by omega)).trans back),
    row,bound,(ret.same _ (by decide)).trans ((wire.stable _ (by decide) (by omega)).trans next),?_⟩
  · simp only [List.length_cons,List.length_nil,gatherFee];omega
  exact buf.copy (fun _ _ _=>(ret.same _ (by omega)).trans (wire.stable _ (by omega) (by omega)))

#print axioms gatherRun
end Awake
end Bit
end PortEpoch.Physical.Reader
