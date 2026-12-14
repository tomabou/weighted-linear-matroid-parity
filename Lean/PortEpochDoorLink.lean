import PortEpochDoorAncestor
/-! The old winner supplies the ancestor, endpoint gate, and active tip
in the post-clock directory. Preserve the child-strip addresses. -/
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



open PortChart.Exit.Station (father)
open PortSeat (handle)

def otherTip := equal 34 13 (block [.mov 34 14]) (block [.mov 34 13])

theorem otherTipRun (sc:Scalars P) (u:Input F P)
    (left:x.index 13=(w.link k).1) (right:x.index 14=(w.link k).2) (bud:x.index 34=w.stalk k) :
    ∃y,Runs sc u otherTip x y 4 ∧ Quiet x y 34 35 ∧ y.index 34=w.tip k := by
  by_cases eq:x.index 34=x.index 13
  · refine ⟨_,(Runs.eq eq (straight sc u x [.mov 34 14]) _).mono (by decide),
      qblock sc x _ (by decide),?_⟩
    change x.index 14=_
    cases code : w.sets k (w.link k).1 with
    | false => rw [Books.tip,code];exact right
    | true =>
      rw [Books.stalk,code] at bud
      rw [Books.tip,code];exact right.trans (bud.symm.trans (eq.trans left))
  refine ⟨_,Runs.ne eq (straight sc u x [.mov 34 13]) _,qblock sc x _ (by decide),?_⟩
  change x.index 13=_
  cases code : w.sets k (w.link k).1 with
  | true => rw [Books.tip,code];exact left
  | false =>
    rw [Books.stalk,code] at bud
    exact False.elim (eq (bud.trans left.symm))

def connected := block [.mov 43 24,.mov 44 26,.lit 10 0] ;;ₚ root ;;ₚ above ;;ₚ otherTip

theorem connectedRun (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (m:k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (entry:x.index 42=mark u.n R)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u connected x y (53*physical u.n+35) ∧ Quiet x y 10 45 ∧
      y.index 41=x.index 41 ∧ y.index 42=mark u.n R ∧
      y.index 43=x.index 24 ∧ y.index 44=x.index 26 ∧
      y.index 32=father old.desk (w.stalk k) ∧
      y.index 33=old.desk.s.entry (w.stalk k) ∧ y.index 34=w.tip k := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  have age:=b.bank.space.upper
  have top : 128≤R:=by omega
  have small:=(boundOf a v b m).low
  obtain ⟨l,_,r,_⟩:=b.bank.interval m
  let start:=after sc x [.mov 43 24,.mov 44 26,.lit 10 0]
  have e : Quiet x start 10 45:=qblock sc x _ (by decide)
  have slot:=b.bank.data k m
  have data:=slot.move (y:=start) (fun _ _ _=>e.same _ (by omega)) (fun _ _ _=>e.same _ (by omega)) rfl
  obtain ⟨z,p,c,left,right,raw⟩:=releaseCore sc u (x:=start) b.plan.size entry rfl top
    ((e.same _ (by unfold zeroCell;omega)).trans ptr) data (by omega) (by omega) small
  have all : Quiet x z 10 45 := e.trans ⟨c.vals,c.field,c.res,fun _ _=>c.same _ (by omega)⟩
  have h:=a.mounted.st
  have live:=h.armed.ready.live
  have plus:old.desk.s.g.role (w.stalk k)=.plus:=(h.flag m pay).2
  have prev:old.desk.s.prev (old.desk.s.g.block (w.stalk k))=some (father old.desk (w.stalk k)):=
    (h.returning m pay).1
  have fit (i) (hi:old.desk.s.g.role i=.plus):i<physical u.n:=
    b.plan.bound _ (show i∈d.shelf.axes by rw [v.shelf];exact live.live hi)
  have dir:=b.plan.dir.copy (y:=z) (fun _ l _=>all.same _ (by unfold mark at l;omega))
  have prev' : (d.bump δ).s.prev ((d.bump δ).s.g.block (w.stalk k))=
      some (father old.desk (w.stalk k)):=(v.prev _ (live.live plus) plus).trans prev
  obtain ⟨j,lift,ci,fa,ga,s₁,s₂⟩:=aboveRun sc u (by unfold mark;omega) dir
    ((c.same _ (by decide)).trans entry) raw (fit _ plus) prev' (fit _ (live.book.parent _ _ plus prev).1)
  obtain ⟨y,q,d₁,t₁⟩:=otherTipRun sc u (s₁.trans left) (s₂.trans right)
    ((ci.same 34 (by decide)).trans raw)
  have k₀ : Quiet start y 11 35 :=
    c.trans ((show Quiet z j 11 35 from ⟨ci.vals,ci.field,ci.res,fun _ _=>ci.same _ (by omega)⟩).trans
      ⟨d₁.vals,d₁.field,d₁.res,fun _ _=>d₁.same _ (by omega)⟩)
  have first:Runs sc u (block [.mov 43 24,.mov 44 26,.lit 10 0]) x start 3:=straight sc u x _
  exact ⟨_,(first.seq (p.seq (lift.seq q))).mono (by omega),
    e.trans ⟨k₀.vals,k₀.field,k₀.res,fun _ _=>k₀.same _ (by omega)⟩,
    k₀.same _ (by decide),(k₀.same _ (by decide)).trans entry,k₀.same _ (by decide),
    k₀.same _ (by decide),(d₁.same _ (by decide)).trans fa,(d₁.same _ (by decide)).trans
      (ga.trans (v.gate _ (live.live plus) plus)),t₁⟩

#print axioms connectedRun
end Awake
end Bit
end PortEpoch.Physical.Reader
