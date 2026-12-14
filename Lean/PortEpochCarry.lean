import PortEpochPosted
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}
open PortCopyWalk (make finalBook EpochComplete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
open PortReplayAt (place Installed)
variable {ret reject root c₀ : Nat} {front back onset more : Program}
    {q₀ : Log F P} {pool : List Nat} {e : PortLedger.Record}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


open PortSeat (Hooks Locator handle table depot hookBound rawDonor)

structure Carry (t : Table) (u : Input F P) (h : Harvest F P) (R : Nat)
    (routes : Nat→List Nat) (z : Ctrl F P) : Prop where
  region : Fenced t u R h.board (allocate t u R h.board)
  arena : Arena t u R z
  pin : z.index (control t u.n+17)=(allocate t u R h.board).A
  log : Logged h (allocate t u R h.board).A z
  hooks : Hooks z u.n R h.ledger routes
  locate : Locator z u.n R
  bound : ∀i∈h.front.desk.shelf.axes,i<physical u.n

variable {routes : Nat→List Nat}

omit [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem Built.exterior (g : Built t u R h p₀ x y xs)
    (sp : PortFreshBank.Space t u x) (ar : Arena t u R x) :
    Arena t u R y ∧
    (∀i,vault u.n R≤i→i<vault u.n R+16*(physical u.n*physical u.n)→y.index i=x.index i) := by
  have a:=low sp
  have b:=PortFreshBank.before t u
  have L:=g.region.low
  have zone:=g.region.spare
  have pad:=g.region.fixed
  have pos:0<physical u.n:=Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2)
  have wide:R<vault u.n R:=Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
    (Nat.mul_pos pos (Nat.mul_pos pos (FiveBound.width_pos (Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2)))))
  have bk:49≤PortFreshBank.top t u ∧ header t+1<PortFreshBank.top t u:=by unfold PortFreshBank.top;omega
  refine ⟨⟨ar.above,?_,?_,?_⟩,?_⟩
  · rw [g.frame.early (by omega) (by unfold guard;omega) (by omega)]
    exact ar.safe
  · exact (g.frame.early (by omega) (by unfold guard;omega) (by omega)).trans ar.first
  · exact (g.frame.early (by omega) (by unfold guard;omega) (by omega)).trans ar.last
  intro i lo hi
  exact g.frame.ix _ (by unfold guard;omega) (by omega) (by omega) (by omega)

theorem Built.carried (g : Built t u R h (allocate t u R h.board) x y xs)
    (sp : PortFreshBank.Space t u x) (ar : Arena t u R x) (legal : u.Legal)
    (pr : h.Restart sc u routes) (hooks : Hooks x u.n R h.ledger routes) (loc : Locator x u.n R)
    (bound : ∀i∈h.front.desk.shelf.axes,i<physical u.n)
    (logged : Logged h (allocate t u R h.board).A z)
    (step : PortTwin.Masks.Crossing t u (allocate t u R h.board) y z) :
    Carry t u h R routes z := by
  obtain ⟨ay,early⟩:=g.exterior sp ar
  obtain ⟨pin,late⟩:=Pack.preserved legal g.region step g.pin
  have all : ∀i,vault u.n R≤i→i<vault u.n R+16*(physical u.n*physical u.n)→z.index i=x.index i:=
    fun i lo hi=>(late i lo hi).trans (early i lo hi)
  have h₁:=hookBound (R:=R) (Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2)
  have h₂:vault u.n R≤table u.n R ∧ table u.n R≤handle u.n R:=by unfold table handle;omega
  have h₃:depot u.n R=vault u.n R+3*(physical u.n*physical u.n):=rfl
  refine ⟨g.region,step.arena legal sp.even g.region ay,pin,logged,?_,?_,bound⟩
  · exact hooks.move (fun k mk=>bound _ (rawDonor pr k mk))
      (fun _ a b=>all _ (by omega) (by omega)) (fun _ a b=>all _ (by omega) (by omega))
  exact loc.transport (fun _ a b=>all _ (by omega) (by omega))

#print axioms Built.exterior
#print axioms Built.carried
end Ink
end Yard
end Trim
end PortGauge

