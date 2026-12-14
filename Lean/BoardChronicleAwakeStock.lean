import BoardChronicleAwakeRoute
import PortEpochAwake
namespace PortUnary.Signed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (AwakeView reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)
open PortScrub (Written)
open PortGauge.Trim.Yard (roof fence endBox)
open PortGauge.Trim.Yard.Files (Home rootCell links mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.Reopen.Gauge.Stack (retained update)
open PortSeat (Locked)
variable {num past:Nat→Nat} {xs:List Nat}
local notation "imageOut" => projected s p₀ i j a b
local notation "purse" => w.fuse s i j a b
open PortChart.Exit.SignedSweep (Flags)
open PortBatchArchive (Banks)
open PortPivot (Bid)
variable {bid:Bid}
namespace Swiveled
variable (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
include q

theorem banks {L:Labels} (prior:Banks t u bid L x) : Banks t u bid L y := by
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
  refine ⟨prior.tracked.move ?_ ?_,prior.manifest.move ?_,by omega⟩
  · intro i m;exact q.keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
  · intro i m;exact q.keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
  intro i a b;exact q.keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))

theorem flagsNow (prior:Flags t u bid s x) : Flags t u bid (futureLine) y := by
  unfold Flags
  rw [q.parts.1]
  exact q.banks prior

theorem stripsVia (view:AwakeView s.desk p₀ s.mark ms) (prior:PortStrips.Board t u R p₀ x) :
    PortStrips.Board t u R (imageOut) y := by
  have base:PortStrips.Board t u R s.desk x:=by
    refine ⟨prior.pos,?_,?_,?_,?_,prior.rows,prior.cols⟩
    · rw [←view.shelf];exact prior.B
    · rw [←view.shelf];exact prior.D
    · rw [←view.shelf];exact prior.N
    rw [←view.shelf];exact prior.E
  have done:=q.strips base
  exact ⟨done.pos,done.B,done.D,done.N,done.E,done.rows,done.cols⟩

theorem signedVia (view:AwakeView s.desk p₀ s.mark ms) (prior:PortShadow.Signed u.n R x p₀ w) :
    PortShadow.Signed u.n R y (imageOut) (purse) := by
  have base:PortShadow.Signed u.n R x s.desk w:=by
    intro i m
    exact prior i (by rw [view.shelf];exact m)
  intro i m
  exact q.signed base i m

theorem heldAfter (prior:held u.n V old) (low:FiveStore.width old<FiveBound.width u.n) :
    held u.n (future) post :=
  (PortClip.receipt prior (PortChart.Exit.Chronicle.cueTick q.step low q.width)).2

end Swiveled

#print axioms Swiveled.banks
#print axioms Swiveled.signedVia
#print axioms Swiveled.stripsVia
#print axioms Swiveled.heldAfter
end PortUnary.Signed
