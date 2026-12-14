import PortEpochDoorResult
import PortOwnerAwake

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
theorem charged (a : RoundInvariant sc u old w routes storage) (m : k∈w.cs)
    (pay : w.falling old.desk old.mark k=true) (legal : 0<u.m ∧ u.m≤u.n)
    (v : AwakeView old.desk d old.mark ds) :
    Charged u (d.bump δ) (w.stalk k) ∧
      amount (d.bump δ) (w.stalk k)=amount old.desk (w.stalk k) := by
  let i:=w.stalk k
  have h:=a.mounted.st
  have live:=h.armed.ready.live
  have plus : old.desk.s.g.role i=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have sender:=live.live plus
  have enter:=live.book.entrance plus prev
  have gate:=live.bound _ enter.1
  have zero:=live.notIdle enter.1
  have neq := (live.book.parent _ _ plus prev).2.2.1
  have minus : old.desk.s.g.role (old.desk.s.entry i) = .minus := by
    unfold Book.entry
    cases e:old.desk.s.g.role (old.desk.s.gate (old.desk.s.g.block i)) <;> grind only
  have port : d.s.entry i=old.desk.s.entry i:=v.gate _ sender plus
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change i∈d.shelf.axes
    rw [v.shelf];exact sender
  · change d.s.entry i∈d.shelf.axes
    rw [v.shelf,port];exact gate
  · change 0<u.m ∧ u.m≤2*u.g at legal
    have equal : u.n=2*u.g:=rfl
    have eqc : count u=u.g+u.m/2:=rfl
    unfold grand physical
    omega
  change amount (d.bump δ) i=amount old.desk i
  unfold amount;dsimp only
  have pair : (d.bump δ).s.g.h i+(d.bump δ).s.g.h ((d.bump δ).s.entry i)=
      old.desk.s.g.h i+old.desk.s.g.h (old.desk.s.entry i):=by
    change (d.bump δ).s.g.h i+(d.bump δ).s.g.h (d.s.entry i)=_
    rw [port]
    simp only [Desk.bump,Book.bump,ParityGuard.advance,v.height,v.roles,plus,minus,ParityGuard.move]
    grind only
  have same:=congrArg Lex.aux pair
  change ((d.bump δ).s.g.h i).aux+((d.bump δ).s.g.h ((d.bump δ).s.entry i)).aux=
    (old.desk.s.g.h i).aux+(old.desk.s.g.h (old.desk.s.entry i)).aux at same
  rw [same]

theorem boundOf (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (m : k∈w.cs) : Limits w k (2*grand u) (physical u.n) := by
  have h:=a.mounted.st
  have lo (i : Nat) (e : endpoint w k i) : 2*grand u ≤ i:=by
    apply Nat.le_of_not_lt
    intro l
    have z := (raw_iff a.even i).mpr l
    unfold raw at z
    have r:=h.armed.ready.table.part.subset (of_decide_eq_true z)
    have nd:=(List.nodup_append.mp
      (h.escrow.layout.order.nodup_iff.mp h.armed.ready.table.sparse.1)).2.2
    apply nd i r i _ rfl
    exact ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem m,e⟩
  have q:=h.escrow.toNetwork.axes m
  have hi (i : Nat) (r : i∈old.desk.shelf.axes) : i<physical u.n := by
    apply b.plan.bound
    change i∈d.shelf.axes
    rw [v.shelf];exact r
  exact ⟨lo _ (.inl rfl),lo _ (.inr rfl),hi _ q.1,hi _ q.2⟩

theorem bitmapRun (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (m : k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y, Runs sc u (bitmap t) x y (887*physical u.n+169) ∧
      Lens t u R x y (vault u.n R) w.cs.length ∧
      Test y (queueBase t u) (physical u.n) (bitReal sc u old w k) := by
  have p:=b.plan
  obtain ⟨pos,fit,lo,le⟩:=extentBound p.space p.arena
  have age:=b.bank.space.upper
  have high:128≤R:=by omega
  have top : queueBase t u+physical u.n≤mark u.n R:=by unfold mark;omega
  have press : 128≤mark u.n R:=by omega
  obtain ⟨z,r,e,live⟩:=locateRun sc p.space p.arena p.size b.reg
  have h : Panel u (d.bump δ) z (physical u.n) (mark u.n R) (queueBase t u):=by
    refine ⟨p.space.even,pos,fit,top,lo,live.zero,live.price,live.marks,live.cnt,live.twice,
      p.dir.copy (fun j l _=>e.same _ (by omega)),p.bound,?_⟩
    intro i l
    rw [e.vals]
    exact congrArg Lex.aux (p.prices i l)
  obtain ⟨g,eq⟩:=charged (δ:=δ) a m pay p.space.legal v
  have slot := b.bank.data k m
  obtain ⟨ls,_,lm,_⟩:=b.bank.interval m
  have link:(w.link k).1∈(d.bump δ).shelf.axes:=by
    change (w.link k).1∈d.shelf.axes
    rw [v.shelf];exact (a.mounted.st.escrow.toNetwork.axes m).1
  obtain ⟨y,l,f,bits⟩:=rawRun (w:=w.tick old.desk old.mark δ) sc h
    ((e.same 1 (by decide)).trans p.size) live.first live.mask high g
    ((e.same _ (by unfold zeroCell;omega)).trans ptr)
    (slot.move (fun i l _=>e.same i (by omega)) (fun i l _=>e.same i (by omega))
      (by unfold PortGauge.Deck.value;rw [e.vals])) (by omega) (by omega) (p.bound _ link)
  change Test y _ _ (labels sc (grand u) (amount (d.bump δ) (w.stalk k))) at bits
  rw [eq] at bits
  refine ⟨_,(r.seq l).mono (by omega),⟨(show Same x z from ⟨e.field,e.res,fun j _=>congrFun e.vals j⟩).trans f.toSame,?_,
    (f.keep _ (by decide) (by omega)).trans live.cards,(f.keep _ (by decide) (by omega)).trans live.price,
    (f.keep _ (by decide) (by omega)).trans live.marks,(f.keep _ (by decide) (by omega)).trans live.twice,
    (f.keep _ (by decide) (by omega)).trans live.endAt⟩,bits⟩
  intro i m h
  exact (f.keep _ (by omega) h).trans (e.same _ m)


#print axioms charged
#print axioms bitmapRun
end Awake
end Bit
end PortEpoch.Physical.Reader
