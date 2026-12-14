import PortAwakeProjectionReceipt
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline)
open PortRoster (Roster)
open PortScanArena (mark Arena)
open PortClip (Tags Live)
open PortRefresh (Plan)
open PortScrub (Sorted Surround Written)
open Sweeper (Pass Within Plays Cue deck order sweep Realized doneOnce)
open Sweeper.Driver (price)
open FiveStore (Store)
open BoardCalendar (History Log)
open PortCue (sweptBook)
open PortPivotBook (held)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y z : Ctrl F P} {R : Nat}
  {f g : Frontline F P} {w : Books P} {s e : Store F} {r : Roster}
  {V : PortPrefix.Book F P} {d : PortLedger.Record} {l : Log F P}
  {ds : List Cue} {xs : List Nat}

open PortOwnerView (AwakeView reshape)
open PortArm.Donor (Tagged)
open PortScrub (SortedAwakeView)
open ForestLine.Executable (Desk)
variable {panel : Desk F P} {ms : Nat→Option Nat}

open PortGauge.Trim.Yard (vault roof fence endBox)
open PortGauge.Trim.Yard.Files (Home rootCell links mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready)
variable {num past : Nat→Nat}

variable (q : AwakeObserved sc t u R x y r s e V f w panel ms)
include q

theorem AwakeObserved.signed (old : PortShadow.Signed u.n R x f.desk w) :
    PortShadow.Signed u.n R y (Sweeper.sweep f).desk w := by
  intro i mi
  unfold PortDeadlineMerge.key
  rw [q.value]
  exact old i (q.path.structural.2.2.2.1 ▸ mi)

theorem AwakeObserved.saved (old : PortFreshBank.Stored t u x xs) :
    PortFreshBank.Stored t u y xs := by
  have := PortScanArena.below t u
  have := PortFreshBank.before t u
  have := q.plan.arena.above
  have := PortScanArena.band u.n R
  apply old.keep
  intro i lo hi
  exact q.keep _ (by omega) (by omega) (.inl (by omega))

theorem AwakeObserved.zero (old : PortClipVacant.Zero (FiveStore.eval s) xs) :
    PortClipVacant.Zero (FiveStore.eval e) xs := PortScrub.emptySlots old q.plays

theorem AwakeObserved.strips (old : PortStrips.Board t u R f.desk x) :
    PortStrips.Board t u R (Sweeper.sweep f).desk y := by
  have hi := PortScanArena.band u.n R
  have start := q.plan.arena.above
  have := PortScanArena.below t u
  have keep : PortStrips.Preserved u.n R x y := by
    intro i lo last
    unfold PortStrips.base at lo
    unfold PortStrips.output at last
    exact q.keep i (by omega) (by omega) (.inl (by omega))
  have n := old.copy keep
  obtain ⟨b,d,c,a⟩ := unchanged q.path
  exact ⟨n.pos,by rw [b];exact n.B,by rw [d];exact n.D,by rw [c];exact n.N,
    by rw [a];exact n.E,n.rows,n.cols⟩

theorem AwakeObserved.preserved (i : Nat) (lo : R+296*PortBill.physical u.n≤i)
    (hi : i<roof u.n R) : y.index i=x.index i := by
  have pos := q.plan.space.legal
  have h := (PortGauge.Trim.Yard.fence R (Nat.lt_of_lt_of_le pos.1 pos.2)).2.1
  unfold endBox at h
  exact q.steady.same _ lo (by omega)

theorem AwakeObserved.home (h : Home x u.n R (vault u.n R) w num past) :
    Home y u.n R (vault u.n R) w num past := by
  have pos := q.plan.space.legal
  have space := PortGauge.Trim.Yard.Files.space (Nat.lt_of_lt_of_le pos.1 pos.2) h.short R
  have := space.bounds
  have := space.nonzero
  refine ⟨h.distinct,h.short,h.inside,h.unique,?_,?_⟩
  · intro k m
    obtain ⟨lo,hi,u₀,l₀⟩ := h.interval m
    refine (h.data k m).move ?_ ?_ ?_
    · intro i a b;exact q.preserved _ (by omega) (by omega)
    · intro i a b;exact q.preserved _ (by omega) (by omega)
    simp only [PortGauge.Deck.value,q.value]
  intro i a
  have m := h.address i a
  have := h.short
  rw [List.length_reverse] at a
  have keep (j : Nat) (l : j=0 ∨ j=2 ∨ j=3) :=
    q.preserved (links (vault u.n R) (PortBill.physical u.n) i+j)
      (by unfold links; omega) (by unfold links;omega)
  exact ⟨(keep 0 (by decide)).trans m.price,(keep 2 (by decide)).trans m.left,
    (keep 3 (by decide)).trans m.right⟩

theorem AwakeObserved.ready (h : Ready t u R x s r w panel ms num past) :
    Ready t u R y e r w (reshape (Sweeper.sweep f).desk panel) ms num past := by
  have := h.bank.space.bounds
  have := h.bank.space.nonzero
  refine ⟨q.plan,q.live,q.tags,?_,q.home h.bank.toHome,h.bank.space,q.plan.dir,h.bank.link,?_⟩
  · exact ⟨(q.preserved _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans h.reg.base,
      (q.preserved _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans h.reg.endAt⟩
  apply h.bank.keys.move
  intro i lo hi
  unfold mirror at lo
  exact q.preserved i (by omega) (by omega)

theorem AwakeObserved.flat (old : PortShadow.Signed u.n R x panel w) :
    PortShadow.Signed u.n R y (reshape (Sweeper.sweep f).desk panel) w := by
  have read : PortShadow.Signed u.n R x f.desk w := fun i m=>old i (by rw [q.start.shelf];exact m)
  exact q.signed read

theorem AwakeObserved.locator (old : PortSeat.Locator x u.n R) : PortSeat.Locator y u.n R := by
  have pos:=q.plan.space.legal
  exact q.steady.locator (k:=0) (by unfold PortBill.physical;omega) old

theorem AwakeObserved.locked {routes : Nat→List Nat} (old : PortSeat.Locked x u.n R w routes)
    (b : ∀j∈w.cs,Reopen.bud w j<PortBill.physical u.n) :
    PortSeat.Locked y u.n R w routes := by
  have pos:=q.plan.space.legal
  exact q.steady.locked (k:=0) (by unfold PortBill.physical;omega) old b


#print axioms AwakeObserved.signed
#print axioms AwakeObserved.saved
#print axioms AwakeObserved.zero
#print axioms AwakeObserved.strips
#print axioms AwakeObserved.preserved
#print axioms AwakeObserved.home
#print axioms AwakeObserved.ready
#print axioms AwakeObserved.flat
#print axioms AwakeObserved.locator
#print axioms AwakeObserved.locked

end PortChart.Exit.SignedSweep
