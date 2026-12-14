import PortChartSignedSurvey
import PortChartSignedLoaded
import PortOwnerAdvance
import PortChartSignedFire

/-! A capped physical arrival is either the earliest contact or the
maturing charge itself. A simultaneous arrival always matures the cut.
This bridge permits compact aliases for all live owner pointers. -/
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline Desk)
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

open PortBatchArchive (Banks)
open PortEpoch (Survey Pages)
open PortPivot (Bid)
open ParityGuard (Closed)
open RoundState.Rotor (Ready Sheet)
variable {X : Sheet F P} {bid : Bid}

open PortOwnerView (View)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}

def populateVia (a : Ready sc u X) (view : View X.line.desk a₀ X.line.mark ds)
    (file : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r X.book a₀ ds num past)
    (prior : held u.n V s) (old : Realized X.line s) (flags : Flags t u bid X.line x) :
    Survey t sc u V x where
  line := X.line
  purse := X.book
  notes := X.words
  routes := X.routes
  bid := bid
  store := s
  present := a.state.present
  diary := a.state.diary
  roots := a.state.roots
  folios := a.state.folios
  aliases := ⟨id,by rw [←view.shelf];exact file.plan.bound,
    by rw [List.map_id,←view.shelf];exact file.plan.clear⟩
  buffer := file.live
  table := fun i m j n=>(old.1 i m j n).symm
  history := prior
  flags := flags

theorem populatedVia (a : Ready sc u X) (view : View X.line.desk a₀ X.line.mark ds)
    (file : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r X.book a₀ ds num past)
    (prior : held u.n V s) (old : Realized X.line s) (flags : Flags t u bid X.line x) :
    Pages (populateVia a view file prior old flags) :=
  ⟨a.state.both,⟨X.pages,a.state.prior⟩,a.state.escorts⟩

theorem aligned (view : View X.line.desk a₀ X.line.mark ds)
    (plan : Plan t u R x r a₀) :
    (PortRefresh.rows u.n X.line.desk).Perm X.line.desk.shelf.rows ∧
    (PortRefresh.cols u.n X.line.desk).Perm X.line.desk.shelf.cols := by
  unfold PortRefresh.rows PortRefresh.cols
  rw [←view.shelf]
  exact plan.perm

structure Marks (X : Sheet F P) (x:Ctrl F P) (δ : Lex P) : Prop where
  actual : contactTime x = δ+δ
  branch : beforeContact x X.book X.line.desk X.line.mark=true ↔ X.cap=some (δ+δ)

theorem markClock {a : Ready sc u X}
    (view : View X.line.desk a₀ X.line.mark ds)
    (plan : Plan t u R x r a₀)
    (evt : RoundState.Trigger a.state δ) (d : Cutoff.Decoded X.line.desk u.n X.cap x) :
    Marks X x δ := by
  have perm := aligned view plan
  have exactTime := d.date _ (evt.ordered perm.1 perm.2).2
  refine ⟨exactTime,?_⟩
  unfold beforeContact
  rw [exactTime]
  change PortSignedCap.takeBefore X.cap _=true ↔ X.cap=some (δ+δ)
  cases h : X.cap with
  | none => simp [PortSignedCap.takeBefore]
  | some c =>
    have cmp : δ+δ≤c:=evt.first.2 c (.inl h)
    simp only [PortSignedCap.takeBefore,decide_eq_true_eq,Option.some.injEq]
    exact ⟨fun q=>Std.le_antisymm q cmp,fun e=>by rw [e];exact Std.le_refl _⟩

theorem Marks.date (m : Marks X x δ) (view : View X.line.desk a₀ X.line.mark ds)
    (net: Network u X.line.desk X.line.mark X.book) :
    if beforeContact x X.book a₀ ds then X.book.cap a₀ ds=some (δ+δ)
    else contactTime x=δ+δ := by
  unfold beforeContact
  rw [view.cap net]
  split
  · exact m.branch.mp (by assumption)
  exact m.actual

#print axioms populatedVia
#print axioms aligned
#print axioms markClock
#print axioms Marks.date
end PortChart.Exit.SignedSweep
