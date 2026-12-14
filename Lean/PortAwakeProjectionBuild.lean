import PortAwakeProjectionBuilder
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

def awakeFront (f : Frontline F P) (panel : Desk F P) (ms : Nat→Option Nat) : Frontline F P :=
  ⟨panel,ms,f.pool⟩

theorem boundAwakeView (p : Plan t u R x r panel) (view : AwakeView f.desk panel f.mark ms) :
    Within (PortBill.physical u.n) f := by
  intro i hi
  exact p.bound i (by rw [view.shelf];exact hi)

theorem buildAwakeView (a : Station sc u f w) (p : Plan t u R x r panel) (sign : PortArm.Donor.Tagged (mark u.n R) (PortBill.physical u.n) x ms)
    (view : AwakeView f.desk panel f.mark ms)
    (wide : 128 ≤ header t) :
    ∃ y ds, Runs sc u (PortScrub.build t) x y (598*PortBill.physical u.n+104) ∧
      Surround (PortBill.physical u.n) (mark u.n R) x y ∧
      SortedAwakeView (PortBill.physical u.n) (mark u.n R) y f (awakeFront f panel ms) ds := by
  obtain ⟨z,start,fr,init⟩ := PortScrub.seedRun sc p.space p.arena p.size
  have m : Surround (PortBill.physical u.n) (mark u.n R) x z := Surround.ofLow fr
  have move : PortRefresh.Resident t u R x z := fun i v => fr.same i (by omega)
  have a₀ := p.relocated move (by
    intro i hi
    unfold PortDeadlineMerge.key
    rw [fr.val]
    exact p.prices i hi)
  have ⟨lo,_,hi,b⟩ := p.geo wide
  have role : ∀ i,i∈panel.shelf.axes →
      z.index (PortScrub.roles (mark u.n R) (PortBill.physical u.n)+i)=
        PortClockShift.code (panel.s.g.role i) := by
    intro i hi
    rw [show PortScrub.roles (mark u.n R) (PortBill.physical u.n)=PortRole.bank u.n R by
      unfold PortScrub.roles mark PortRole.bank; omega]
    exact a₀.words i hi
  obtain ⟨y,ds,built,h,saved⟩ := PortScrub.prepareAwakeView (o:=awakeFront f panel ms) a (boundAwakeView p view) init
    ⟨by omega,by unfold mark;omega⟩ (by unfold mark;omega)
    view a₀.dir (m.tags (f:=awakeFront f panel ms) b sign) p.sides a₀.encoded role
  exact ⟨y,ds,(start.seq built).mono (by omega),m.trans h,saved⟩

theorem refreshAwakeView (p : Plan t u R x r panel) (wide : 128 ≤ header t)
    (fr : Surround (PortBill.physical u.n) (mark u.n R) x y)
    (sr : SortedAwakeView (PortBill.physical u.n) (mark u.n R) y f (awakeFront f panel ms) ds) : Plan t u R y r panel := by
  obtain ⟨lo,_,hi,b⟩ := p.geo wide
  have keep (i : Nat) (h : i=1 ∨ header t≤i ∧ i<R) : y.index i=x.index i :=
    fr.keep _ (by omega) (.inl (by unfold mark;omega))
  have := PortFreshBank.before t u
  have := PortScanArena.below t u
  have := p.arena.above
  have := PortScanArena.order t u
  have space : PortFreshBank.Space t u y :=
    ⟨⟨(keep _ (by omega)).trans p.space.dim,
      (keep _ (by omega)).trans p.space.pairs,p.space.small,
      by rw [keep _ (by omega)];exact p.space.room⟩,
      (keep _ (by omega)).trans p.space.rank,
      by rw [keep _ (by omega)];exact p.space.high,p.space.even,p.space.legal⟩
  refine ⟨(fr.safe wide).arena p.arena,space,(keep _ (.inl rfl)).trans p.size,
    sr.dir,?_,p.sides,p.clear,p.bound,p.words.copy (fr.same b) p.bound,?_⟩
  · intro i hi
    change i < PortBill.physical u.n at hi
    exact (keep _ (by omega)).trans (p.encoded _ hi)
  intro i hi
  unfold PortDeadlineMerge.key
  rw [fr.val]
  exact p.prices i hi
theorem executeAwakeView (a : Station sc u f w) (plan : Plan t u R x r panel)
    (view : AwakeView f.desk panel f.mark ms)
    (buf : Live t u s x) (base : Realized f s)
    (calm : f.desk.s.Calm f.desk.shelf.M)
    (sr : SortedAwakeView (PortBill.physical u.n) (mark u.n R) x f (awakeFront f panel ms) ds) :
    ∃ y e, Runs sc u (PortScrub.execute t) x y
        (price t (FiveBound.width u.n) (deck f (order f)).length) ∧
      Written t u x y e ∧ Plays (PortBill.physical u.n) s (deck f (order f)) e ∧
      Realized (Sweeper.sweep f) e ∧ FiveStore.width e=FiveStore.width s := by
  obtain ⟨trail,_,_⟩ := doneOnce a calm
  obtain ⟨postS,path,fin,eq⟩ := trail.plays base (boundAwakeView plan view)
  have p := PortCue.shuffle a sr.perm sr.proper path
  obtain ⟨z,c,buff,fr,_⟩ := Sweeper.Driver.loop p buf
    (PortDispatch.capacity _) (sr.input plan.arena)
  rw [sr.perm.length_eq] at c
  exact ⟨RollCode.pack x z x.pc,postS,PortScanArena.liftRun sc u c,⟨buff,fr,rfl,rfl⟩,
    path,fin,eq⟩


#print axioms boundAwakeView
#print axioms buildAwakeView
#print axioms refreshAwakeView
#print axioms executeAwakeView

end PortChart.Exit.SignedSweep
