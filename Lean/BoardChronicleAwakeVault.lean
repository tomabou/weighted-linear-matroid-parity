import BoardChronicleAwakeStable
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
namespace Swiveled
variable (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
include q
theorem preserved (i : Nat) (lo : R+296*PortBill.physical u.n≤i)
    (hi : i<roof u.n R) : y.index i=x.index i := by
  have pos := q.plan.space.legal
  have h := (PortGauge.Trim.Yard.fence R (Nat.lt_of_lt_of_le pos.1 pos.2)).2.1
  unfold endBox at h
  exact q.steady.same _ lo (by omega)

theorem home (h : Home x u.n R (vault u.n R) w num past) :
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

theorem ready (h : Ready t u R x old rr w p₀ ms num past) :
    Ready t u R y post rr (purse) (imageOut) ms num past := by
  rw [q.sameBook]
  have := h.bank.space.bounds
  have := h.bank.space.nonzero
  refine ⟨q.plan,q.live,q.tags,?_,q.home h.bank.toHome,h.bank.space,q.plan.dir,h.bank.link,?_⟩
  · exact ⟨(q.preserved _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans h.reg.base,
      (q.preserved _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans h.reg.endAt⟩
  apply h.bank.keys.move
  intro i lo hi
  unfold mirror at lo
  exact q.preserved i (by omega) (by omega)

#print axioms ready
end Swiveled
end PortUnary.Signed
