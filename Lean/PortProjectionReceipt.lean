import PortProjectionBuild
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

open PortOwnerView (View reshape)
open PortArm.Donor (Tagged)
open PortScrub (SortedView)
open ForestLine.Executable (Desk)
variable {panel : Desk F P} {ms : Nat→Option Nat}

theorem revisitView (h : Plan t u R x r panel) (tag : Tags u R x (physicalFront f panel ms))
    (view : View f.desk panel f.mark ms)
    (p : Written t u x y e) (path : Pass sc u w f xs g) :
    Plan t u R y r (reshape g.desk panel) ∧
    PortArm.Donor.Tagged (mark u.n R) (PortBill.physical u.n) y ms ∧
    View g.desk (reshape g.desk panel) g.mark ms := by
  obtain ⟨rows,cols⟩ := PortScrub.unchanged path
  have axes := path.structural.2.2.2.1
  have book := path.structural.1
  have names := path.structural.2.1
  have post : View g.desk (reshape g.desk panel) g.mark ms := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · change ∀i∈g.desk.shelf.axes,2*panel.s.g.block i∈g.desk.shelf.axes
      rw [axes];exact view.active
    · change ∀i∈g.desk.shelf.axes,g.desk.s.g.block (2*panel.s.g.block i)=g.desk.s.g.block i
      rw [axes,book];exact view.owns
    · change ∀i∈g.desk.shelf.axes,∀j∈g.desk.shelf.axes,
        g.desk.s.g.block i=g.desk.s.g.block j→panel.s.g.block i=panel.s.g.block j
      rw [axes,book];exact view.together
    · change ∀i∈g.desk.shelf.axes,panel.s.prev (panel.s.g.block i)=g.desk.s.prev (g.desk.s.g.block i)
      rw [axes,book];exact view.prev
    · change ∀i∈g.desk.shelf.axes,panel.s.gate (panel.s.g.block i)=g.desk.s.gate (g.desk.s.g.block i)
      rw [axes,book];exact view.gate
    · change ∀i∈g.desk.shelf.axes,ms (panel.s.g.block i)=g.mark (g.desk.s.g.block i)
      rw [axes,book,names];exact view.tags
    change ∀k j,ms k=some j→j∈g.desk.shelf.axes ∧ panel.s.g.block j=k
    rw [axes];exact view.anchors
  have ax : (reshape g.desk panel).shelf.axes=panel.shelf.axes := axes.trans (by rw [view.shelf])
  have viewSide := h.sides
  rw [view.shelf] at viewSide
  refine ⟨⟨p.arena h.arena,space h.space p,p.buffer.live.factors.dim,
    PortOwnerView.reshape.directory (d:=panel) (h.dir.copy ?_) g.desk,p.data h.arena h.encoded,
    ?_,by rw [ax];exact h.clear,by rw [ax];exact h.bound,?_,?_⟩,?_,post⟩
  · intro i lo hi
    unfold PortArm.limit at hi
    unfold mark at lo hi
    exact p.region h.arena _ (by omega) (by omega)
  · change PortRoster.Shows _ _ false g.desk.shelf.rows g.desk.shelf.cols
    rw [rows,cols];exact viewSide
  · intro i hi
    change _=PortClockShift.code (g.desk.s.g.role i)
    rw [book,←view.roles]
    exact h.words.copy (p.same h.arena) h.bound _ (ax ▸ hi)
  · intro i hi
    change _=g.desk.s.g.h i
    unfold PortDeadlineMerge.key
    rw [p.val,book,←view.height]
    exact h.prices i (ax ▸ hi)
  intro i l
  refine (p.region h.arena _ ?_ ?_).trans (tag i l)
  all_goals unfold PortArm.Donor.bank mark;omega

structure Observed (sc : Scalars P) (t : Table) (u : Input F P) (R : Nat)
    (x y : Ctrl F P) (r : Roster) (s e : Store F) (V : PortPrefix.Book F P)
    (f : Frontline F P) (w : Books P) (panel : Desk F P) (ms : Nat→Option Nat) : Prop where
  layout : ∃z, Surround (PortBill.physical u.n) (mark u.n R) x z ∧ Arena t u R z ∧
    Written t u z y e
  plan : Plan t u R y r (reshape (Sweeper.sweep f).desk panel)
  tags : PortArm.Donor.Tagged (mark u.n R) (PortBill.physical u.n) y ms
  start : View f.desk panel f.mark ms
  view : View (Sweeper.sweep f).desk (reshape (Sweeper.sweep f).desk panel) (Sweeper.sweep f).mark ms
  live : Live t u e y
  plays : Plays (PortBill.physical u.n) s (deck f (order f)) e
  held : PortPivotBook.held u.n (sweptBook u f V) e
  real : Realized (Sweeper.sweep f) e
  width : FiveStore.width e=FiveStore.width s
  path : Pass sc u w f (order f) (Sweeper.sweep f)
  clear : Sweeper.Clear (Sweeper.sweep f)
  size : (deck f (order f)).length ≤ f.width
  action : ∀d,Chronicle.Action u.n d d V (sweptBook u f V)

theorem runView (a : Station sc u f w) (p : Plan t u R x r panel)
    (sign : PortArm.Donor.Tagged (mark u.n R) (PortBill.physical u.n) x ms)
    (view : View f.desk panel f.mark ms)
    (wide : 128 ≤ header t) (calm : f.desk.s.Calm f.desk.shelf.M)
    (prior : held u.n V s) (base : Realized f s) (buf : Live t u s x) :
    ∃y e, Runs sc u (PortScrub.cmd t) x y (fee t u.n f) ∧
      Observed sc t u R x y r s e V f w panel ms := by
  obtain ⟨z,ds,init,fr,sr⟩ := buildView a p sign view wide
  have pm := refreshView p wide fr sr
  have wr := fr.tags (f:=physicalFront f panel ms) (p.geo wide).2.2.2 sign
  obtain ⟨y,e,fin,edit,play,real,width⟩ := executeView a pm view
    ((fr.safe wide).buffer p.arena buf) base calm sr
  obtain ⟨path,clear,size⟩ := doneOnce a calm
  obtain ⟨p₁,tags,post⟩ := revisitView pm wr view edit path
  have saved := PortCue.runMore prior (PortCue.budgeted buf.small (PortCue.groupedExact a play).2.1)
  have saved₁ : PortPivotBook.held u.n (sweptBook u f V) e := by
    unfold held sweptBook PortCue.append;simpa only [Nat.add_zero] using! saved
  exact ⟨y,e,init.seq fin,⟨z,fr,pm.arena,edit⟩,p₁,tags,view,post,edit.buffer,play,
    saved₁,real,width,path,clear,
    Nat.le_trans (Sweeper.deckSize f (order f)) (Nat.le_of_eq size),fun d=>Chronicle.Action.sweep V d a play⟩

variable (q : Observed sc t u R x y r s e V f w panel ms)
include q

theorem Observed.history (same : l.desk=f.desk) :
    History sc l (l.rebind (Sweeper.sweep f).desk) := (rebind q.path same).1

theorem Observed.adjust (same : l.desk=f.desk) :
    BoardCalendar.Adjust sc l (l.rebind (Sweeper.sweep f).desk) := (rebind q.path same).2

theorem Observed.value : y.value=x.value := by
  obtain ⟨_,fr,_,edit⟩ := q.layout
  exact edit.val.trans fr.val

theorem Observed.result : y.result=x.result := by
  obtain ⟨_,fr,_,edit⟩ := q.layout
  exact edit.res.trans fr.res

theorem Observed.keep (i : Nat)
    (lo : PortScanArena.key t u.n ≤ i) (hi : i < PortScanArena.limit u.n R)
    (slot : i < R+256*PortBill.physical u.n ∨
      R+262*PortBill.physical u.n ≤ i ∧
        (i < R+281*PortBill.physical u.n ∨ R+290*PortBill.physical u.n ≤ i)) :
    y.index i=x.index i := by
  obtain ⟨_,fr,ar,edit⟩ := q.layout
  have := PortScanArena.below t u
  have := PortFreshBank.before t u
  exact (edit.free ar i lo hi).trans (fr.keep _ (by omega) (by
    unfold PortScrub.stop PortScrub.workBase mark;omega))

theorem Observed.steady : PortGrowth.Steady x y u.n R := by
  have := q.plan.arena.above
  have := PortScanArena.below t u
  exact ⟨fun i lo hi=>q.keep i (by omega) hi (by omega),fun i _=>congrFun q.value i⟩

#print axioms revisitView
#print axioms runView
#print axioms Observed.history
#print axioms Observed.adjust
#print axioms Observed.value
#print axioms Observed.result
#print axioms Observed.keep
#print axioms Observed.steady

end PortChart.Exit.SignedSweep
