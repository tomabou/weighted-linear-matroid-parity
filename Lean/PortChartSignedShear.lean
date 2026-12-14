import PortChartSignedBuild
import BoardChroniclePulse

/-! A signed logical sweep compiles to real scalar shears. The grouped
invoice is not a different semantic program: both orders give the very
same store, and neither changes the width or reset count. -/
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

theorem recorded (h : Station sc u f w)
    (path : Plays (PortBill.physical u.n) s (deck f (order f)) e)
    (prior : held u.n V s) (low : FiveStore.width s < FiveBound.width u.n) (d : PortLedger.Record) :
    held u.n (sweptBook u f V) e ∧ Chronicle.Action u.n d d V (sweptBook u f V) := by
  have groups := (PortCue.groupedExact h path).2.1
  have save := PortCue.runMore prior (PortCue.budgeted low groups)
  exact ⟨by unfold held sweptBook PortCue.append;simpa only [Nat.add_zero] using save,
    Chronicle.Action.sweep V d h path⟩

theorem rebind (path : Pass sc u w f xs g) (same : l.desk=f.desk) :
    History sc l (l.rebind g.desk) ∧ BoardCalendar.Adjust sc l (l.rebind g.desk) := by
  obtain ⟨rows,cols⟩ := PortScrub.unchanged path
  have q : History sc l (l.rebind g.desk) := by
    apply History.layout
    · rw [same,rows]
    · rw [same,cols]
    · intro i _
      rw [same,path.structural.1]
    intro i _
    rw [same,path.structural.1]
  exact ⟨q,.edits q⟩

theorem space (prior : PortFreshBank.Space t u x) (p : Written t u x y e) :
    PortFreshBank.Space t u y := by
  have b := PortFreshBank.before t u
  have c := (PortRoster.regions t u).terminal
  unfold StencilPivotCursor.key at c
  have a := prior.high
  have f := prior.room
  have u0 : PortFreshBank.base t u=extent t u+64*u.n := rfl
  have g : x.index (header t+1)≤y.index (header t+1) := p.frame.base
  have fr : StencilRelink.Frame t (64*u.n) (StencilStartup.directory t u.n)
      (tape x) (tape y) := p.frame
  refine ⟨⟨p.buffer.live.dim,?_,prior.small,Nat.le_trans f g⟩,?_,
    Nat.le_trans a g,prior.even,prior.legal⟩
  · exact (fr.free _ (by omega) (by change _<x.index _;omega)).trans prior.pairs
  exact (fr.free _ (by omega) (by change _<x.index _;omega)).trans prior.rank

theorem revisit (h : Plan t u R x r f.desk) (tag : Tags u R x f)
    (p : Written t u x y e) (path : Pass sc u w f xs g) :
    Plan t u R y r g.desk ∧ Tags u R y g := by
  obtain ⟨rows,cols⟩ := PortScrub.unchanged path
  have axes := path.structural.2.2.2.1
  have book := path.structural.1
  have names := path.structural.2.1
  refine ⟨⟨p.arena h.arena,space h.space p,p.buffer.live.factors.dim,
    ?_,p.data h.arena h.encoded,by rw [rows,cols];exact h.sides,
    by rw [axes];exact h.clear,by rw [axes];exact h.bound,?_,?_⟩,?_⟩
  · rw [book]
    apply h.dir.copy
    intro i lo hi
    unfold PortArm.limit at hi
    unfold mark at lo hi
    exact p.region h.arena _ (by omega) (by omega)
  · intro i hi
    rw [book]
    exact h.words.copy (p.same h.arena) h.bound _ (axes ▸ hi)
  · intro i hi
    unfold PortDeadlineMerge.key
    rw [p.val,book]
    exact h.prices i (axes ▸ hi)
  unfold Tags
  rw [names]
  intro i l
  refine (p.region h.arena _ ?_ ?_).trans (tag i l)
  all_goals unfold PortArm.Donor.bank mark;omega

theorem execute (a : Station sc u f w) (plan : Plan t u R x r f.desk)
    (buf : Live t u s x) (base : Realized f s)
    (calm : f.desk.s.Calm f.desk.shelf.M)
    (sr : Sorted (PortBill.physical u.n) (mark u.n R) x f ds) :
    ∃ y e, Runs sc u (PortScrub.execute t) x y
        (price t (FiveBound.width u.n) (deck f (order f)).length) ∧
      Written t u x y e ∧ Plays (PortBill.physical u.n) s (deck f (order f)) e ∧
      Realized (Sweeper.sweep f) e ∧ FiveStore.width e=FiveStore.width s := by
  obtain ⟨trail,_,_⟩ := doneOnce a calm
  obtain ⟨postS,path,fin,eq⟩ := trail.plays base plan.bound
  have p := PortCue.shuffle a sr.perm sr.proper path
  obtain ⟨z,c,buff,fr,_⟩ := Sweeper.Driver.loop p buf
    (PortDispatch.capacity _) (sr.input plan.arena)
  rw [sr.perm.length_eq] at c
  exact ⟨RollCode.pack x z x.pc,postS,PortScanArena.liftRun sc u c,⟨buff,fr,rfl,rfl⟩,
    path,fin,eq⟩

#print axioms recorded
#print axioms rebind
#print axioms space
#print axioms revisit
#print axioms execute
end PortChart.Exit.SignedSweep
