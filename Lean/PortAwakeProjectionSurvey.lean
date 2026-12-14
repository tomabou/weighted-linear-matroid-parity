import PortAwakeProjectionFare
import PortChartSignedSurvey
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

open PortBatchArchive (Banks)
open PortEpoch (Survey Pages)
open PortPivot (Bid)
open ParityGuard (Closed)
open RoundState.Rotor (Ready Sheet)
variable {X : Sheet F P} {bid : Bid}

theorem AwakeObserved.banks (q : AwakeObserved sc t u R x y r s e V f w panel ms)
    {L : Labels} (old : Banks t u bid L x) : Banks t u bid L y := by
  have lo := PortScanArena.below t u
  have g := q.plan.arena.above
  have h := PortScanArena.band u.n R
  have p := PortScanArena.order t u
  have stop := PortFreshBank.before t u
  have lo₀ : PortFreshBank.base t u=extent t u+PortBill.physical u.n := rfl
  have end₀ : extent t u=positions t u+ParityPriceDigits.count u := rfl
  have end₁ : queueBase t u=flags t u.n+ParityPriceDigits.count u := rfl
  have k := q.plan.space.room
  unfold PortFreshBank.top at g
  refine ⟨old.tracked.move ?_ ?_,old.manifest.move ?_,by omega⟩
  · intro i m;exact q.keep _ (by omega) (by omega) (.inl (by omega))
  · intro i m;exact q.keep _ (by omega) (by omega) (.inl (by omega))
  intro i a b;exact q.keep _ (by omega) (by omega) (.inl (by omega))

theorem AwakeObserved.flags (q : AwakeObserved sc t u R x y r s e V f w panel ms)
    (old : Flags t u bid f x) : Flags t u bid (Sweeper.sweep f) y := by
  unfold Flags
  rw [q.path.structural.2.2.2.2.1]
  exact q.banks old

def populateAwake (a : Ready sc u X) (h : PortRefresh.Plan t u R x r (reshape X.line.desk panel))
    (live : Live t u s x) (prior : held u.n V s) (real : Realized X.line s)
    (flags : Flags t u bid X.line x) : Survey t sc u V x where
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
  aliases := ⟨id,h.bound,by rw [List.map_id];exact h.clear⟩
  buffer := live
  table := fun i m j n=>(real.1 i m j n).symm
  history := prior
  flags := flags

theorem populatedAwake (a : Ready sc u X) (h : PortRefresh.Plan t u R x r (reshape X.line.desk panel))
    (live : Live t u s x) (prior : held u.n V s) (real : Realized X.line s)
    (flags : Flags t u bid X.line x) : Pages (populateAwake a h live prior real flags) :=
  ⟨a.state.both,⟨X.pages,a.state.prior⟩,a.state.escorts⟩

def AwakeObserved.survey (q : AwakeObserved sc t u R x y r s e V X.line X.book panel ms)
    (a : Ready sc u X) (closed : Closed X.line.desk.s.g X.line.desk.shelf.M)
    (old : Flags t u bid X.line x) : Survey t sc u (sweptBook u X.line V) y :=
  populateAwake (a.before closed) q.plan q.live q.held q.real (q.flags old)

theorem AwakeObserved.pages (q : AwakeObserved sc t u R x y r s e V X.line X.book panel ms)
    (a : Ready sc u X) (closed : Closed X.line.desk.s.g X.line.desk.shelf.M)
    (old : Flags t u bid X.line x) : Pages (q.survey a closed old) :=
  populatedAwake (a.before closed) q.plan q.live q.held q.real (q.flags old)

theorem AwakeObserved.closed (q : AwakeObserved sc t u R x y r s e V X.line X.book panel ms)
    (c : Closed X.line.desk.s.g X.line.desk.shelf.M) :
    Closed X.pre.line.desk.s.g X.pre.line.desk.shelf.M := q.path.fixedClosed c


#print axioms AwakeObserved.banks
#print axioms AwakeObserved.flags
#print axioms populatedAwake
#print axioms AwakeObserved.pages
#print axioms AwakeObserved.closed

end PortChart.Exit.SignedSweep
