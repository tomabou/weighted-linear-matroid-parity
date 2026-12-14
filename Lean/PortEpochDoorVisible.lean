import PortEpochDoorPaint
import BoardDoorBack
/-! Identify exactly the requested split-atomic support. There is no
assumption that the incoming walk is in numeric order, and no call to
the complete decoder at any nested child. -/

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


def chosen (w : Books P) (ask:Nat→Bool) (L ks:List Nat) (i:Nat) :=
  ∃j,j∈ks ∧ ask j=true ∧ L.any (w.sets j)=true ∧ endpoint w j i

variable {ask : Nat → Bool}

theorem chosen.more :
    chosen w ask L (j::ks) i ↔ (ask j=true ∧ L.any (w.sets j)=true ∧ endpoint w j i) ∨
      chosen w ask L ks i := by
  simp only [chosen,List.mem_cons]
  constructor
  · rintro ⟨b,h,a,t,p⟩
    rcases h with rfl|m
    · exact .inl ⟨a,t,p⟩
    exact .inr ⟨b,m,a,t,p⟩
  rintro (h|⟨b,m,h⟩)
  · exact ⟨j,.inl rfl,h⟩
  exact ⟨b,.inr m,h⟩

theorem shellOf (a : RoundInvariant sc u old w routes storage) : Shell u old.desk.shelf w := by
  have h:=a.mounted.st
  exact ⟨h.armed.ready.table,h.escrow.layout,a.mounted.stock.cab.top,h.escrow.own,h.escrow.real⟩

theorem visibleBits (a : RoundInvariant sc u old w routes storage)
    (m : k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (test : ∀j∈w.cs,ask j=true ↔ Child w j k) (i : Nat) :
    (i∈bitReal sc u old w k ∨ chosen w ask (bitReal sc u old w k) w.cs.reverse i ∨ i=w.tip k)
      ↔ i∈requestDoor old w storage k ∧ visible u w k i := by
  have projection:=doorBits a m pay
  have h:=a.mounted.st
  have draw:=a.prior.main.read h.escrow.toNetwork h.ports
  have reach : w.tip k ∈ requestDoor old w storage k:=
    (h.throughSigned m pay a.mounted.stock.cab draw.words).1.terminal
  have both (j:Nat) (c:Child w j k) (e : endpoint w j i) :
      i∈requestDoor old w storage k ↔ (bitReal sc u old w k).any (w.sets j)=true:=by
    have b:=shellOf a
    obtain ⟨l,r⟩:=b.gateSide c.key
    have z:=projection.child j c.key (b.inside c.key m c.ne c.below l)
      (b.inside c.key m c.ne c.below r)
    rcases e with rfl|rfl
    · exact z.1
    exact z.2
  constructor
  · rintro (real|⟨j,mj,t,n,e⟩|rfl)
    · exact ⟨((projection.plain _).mp real).1,.inl ((projection.plain _).mp real).2⟩
    · have c:=(test _ (List.mem_reverse.mp mj)).mp t
      exact ⟨(both j c e).mpr n,.inr (.inr ⟨j,c,e⟩)⟩
    exact ⟨reach,.inr (.inl rfl)⟩
  rintro ⟨mi,l|t|⟨j,c,p⟩⟩
  · exact .inl ((projection.plain _).mpr ⟨mi,l⟩)
  · exact .inr (.inr t)
  exact .inr (.inl ⟨j,List.mem_reverse.mpr c.key,(test _ c.key).mpr c,(both j c p).mp mi,p⟩)

theorem boundOf (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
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

theorem tipFits (h : Limits w k n N) : n≤w.tip k ∧ w.tip k<N := by
  unfold Books.tip
  split
  · exact ⟨h.left,h.low⟩
  exact ⟨h.right,h.high⟩

#print axioms visibleBits
#print axioms boundOf
end Bit
end PortEpoch.Physical.Reader
