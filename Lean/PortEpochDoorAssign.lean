import PortEpochDoorTallied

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

def line := firstLabel ;;ₚ mux ;;ₚ alignStrip

structure Assigned (x y:Ctrl F P) (p N T V C n:Nat) : Prop where
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  fix : ∀i,i<10∨47≤i→(∀j,j<N→i≠lane T j)→y.index i=x.index i
  start : y.index 35=V+8*N
  stop : y.index 46=V+8*N+4*n
  addr : y.index 24=p+N
  row : y.index 28=C
  src : y.index 42=T
  pins : Pins T N C y

theorem assign (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (entry:x.index 42=mark u.n R) (out:x.index 47=queueBase t u)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u line x y (164*physical u.n+48) ∧
      Assigned x y (queueBase t u) (physical u.n) (mark u.n R) (vault u.n R)
        (ownerRow R u w k) w.cs.length := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  have high : 128≤R:=by omega
  have r:128≤mark u.n R:=by unfold mark;omega
  obtain ⟨j,l,f,k₀,save⟩:=firstLabelRun a v b h m entry ptr
  obtain ⟨z,a₀,s,pin⟩:=muxRun sc u r ((f.same _ (by decide)).trans b.plan.size)
    ((f.same _ (by decide)).trans entry) k₀
  have hs (i:Nat) (p:i<10∨35≤i) (q:i<mark u.n R ∨ mark u.n R+2*physical u.n≤i) :
      z.index i=x.index i:=(s.stable _ (by omega) q).trans (f.same _ p)
  have reg:Registry z (physical u.n) R (vault u.n R) w.cs.length := by
    refine ⟨(hs _ (by unfold rootCell;omega) (by unfold rootCell mark;omega)).trans b.reg.base,
      (hs _ (by unfold rootCell;omega) (by unfold rootCell mark;omega)).trans b.reg.endAt⟩
  obtain ⟨y,p,q,first,last,d,g,z₀⟩:=alignRun sc u ((hs _ (by decide) (by omega)).trans b.plan.size)
    ((hs _ (by decide) (by omega)).trans entry) ((hs _ (by decide) (by omega)).trans out) high reg
  refine ⟨_,(l.seq (a₀.seq p)).mono (by omega),q.vals.trans (s.val.trans f.vals),
    q.field.trans (s.field.trans f.field),q.res.trans (s.res.trans f.res),?_,first,last,d,
    g.trans ((s.stable _ (by decide) (by omega)).trans save),
    z₀.trans ((hs _ (by decide) (by omega)).trans entry),?_⟩
  · intro i g off
    rw [q.same _ (by omega),s.fix _ (by omega) off,f.same _ (by omega)]
  intro i hi
  rw [q.same _ (by unfold lane slot;omega),pin _ hi]

#print axioms assign
end Awake
end Bit
end PortEpoch.Physical.Reader
