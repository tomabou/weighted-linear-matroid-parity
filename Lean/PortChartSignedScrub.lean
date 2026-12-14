import PortChartSignedShear

/-! Full signed pre-clock cleanup. The fixed DFS program is re-used with
neither an OpenPhase hypothesis nor a pre-ordered input packet. The
matrix and calendar views refer to the same signed desk and store. -/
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

def fee (t : Table) (n : Nat) (f : Frontline F P) :=
  598*PortBill.physical n+104+price t (FiveBound.width n) (deck f (order f)).length

structure Receipt (sc : Scalars P) (t : Table) (u : Input F P) (R : Nat)
    (x y : Ctrl F P) (r : Roster) (s e : Store F) (V : PortPrefix.Book F P)
    (f : Frontline F P) (w : Books P) : Prop where
  layout : ∃z, Surround (PortBill.physical u.n) (mark u.n R) x z ∧ Arena t u R z ∧
    Written t u z y e
  plan : Plan t u R y r (Sweeper.sweep f).desk
  tags : Tags u R y (Sweeper.sweep f)
  live : Live t u e y
  plays : Plays (PortBill.physical u.n) s (deck f (order f)) e
  held : PortPivotBook.held u.n (sweptBook u f V) e
  real : Realized (Sweeper.sweep f) e
  width : FiveStore.width e=FiveStore.width s
  path : Pass sc u w f (order f) (Sweeper.sweep f)
  clear : Sweeper.Clear (Sweeper.sweep f)
  size : (deck f (order f)).length ≤ f.width
  action : ∀d,Chronicle.Action u.n d d V (sweptBook u f V)

theorem run (a : Station sc u f w) (p : Plan t u R x r f.desk) (sign : Tags u R x f)
    (wide : 128 ≤ header t) (calm : f.desk.s.Calm f.desk.shelf.M)
    (prior : held u.n V s) (base : Realized f s) (buf : Live t u s x) :
    ∃y e, Runs sc u (PortScrub.cmd t) x y (fee t u.n f) ∧
      Receipt sc t u R x y r s e V f w := by
  obtain ⟨z,ds,init,fr,sr⟩ := build a p sign wide
  have pm := refresh p wide fr sr
  have wr := fr.tags (p.geo wide).2.2.2 sign
  obtain ⟨y,e,fin,edit,play,real,width⟩ := execute a pm
    ((fr.safe wide).buffer p.arena buf) base calm sr
  obtain ⟨path,clear,size⟩ := doneOnce a calm
  obtain ⟨panel,tags⟩ := revisit pm wr edit path
  have saved := PortCue.runMore prior (PortCue.budgeted buf.small (PortCue.groupedExact a play).2.1)
  have saved₁ : PortPivotBook.held u.n (sweptBook u f V) e := by
    unfold held sweptBook PortCue.append;simpa only [Nat.add_zero] using saved
  exact ⟨y,e,init.seq fin,⟨z,fr,pm.arena,edit⟩,panel,tags,edit.buffer,play,
    saved₁,real,width,path,clear,
    Nat.le_trans (Sweeper.deckSize f (order f)) (Nat.le_of_eq size),fun d=>Chronicle.Action.sweep V d a play⟩

variable (q : Receipt sc t u R x y r s e V f w)
include q

theorem Receipt.history (same : l.desk=f.desk) :
    History sc l (l.rebind (Sweeper.sweep f).desk) := (rebind q.path same).1

theorem Receipt.adjust (same : l.desk=f.desk) :
    BoardCalendar.Adjust sc l (l.rebind (Sweeper.sweep f).desk) := (rebind q.path same).2

theorem Receipt.value : y.value=x.value := by
  obtain ⟨_,fr,_,edit⟩ := q.layout
  exact edit.val.trans fr.val

theorem Receipt.result : y.result=x.result := by
  obtain ⟨_,fr,_,edit⟩ := q.layout
  exact edit.res.trans fr.res

theorem Receipt.keep (i : Nat)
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

theorem Receipt.steady : PortGrowth.Steady x y u.n R := by
  have := q.plan.arena.above
  have := PortScanArena.below t u
  exact ⟨fun i lo hi=>q.keep i (by omega) hi (by omega),fun i _=>congrFun q.value i⟩

#print axioms run
#print axioms Receipt.history
#print axioms Receipt.adjust
#print axioms Receipt.value
#print axioms Receipt.result
#print axioms Receipt.keep
#print axioms Receipt.steady
end PortChart.Exit.SignedSweep
