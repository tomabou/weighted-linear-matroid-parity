import PortChartGaugeTrimRecover

/-! Deterministic canonical reindexing, label reset and both rounds of physical peeling after a charged replay. -/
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

open Reroll (orderBound)
open PortCopyWalk (Done)

variable [Field F] [DecidableEq F]

theorem Placement.lowerZone (e : Placement t u b p₀) (legal : u.Legal) :
    key t u.n+2≤p₀.M ∧ 49≤p₀.M ∧ p₀.M+physical u.n=positions t u ∧
      extent t u+physical u.n≤control t u.n ∧ key t u.n+2≤control t u.n ∧
      extent t u≤p₀.A ∧ p₀.M+physical u.n≤control t u.n := by
  have m := e.mask
  have order := e.order
  obtain ⟨k,j,r⟩ := orderBound legal t
  have lo := Deck.floor t u.n
  have size : positions t u=queueBase t u+2*physical u.n := rfl
  change extent t u+physical u.n≤control t u.n at r
  omega

theorem Resident.bundle (a : Resident t u b p₀ x) (legal : u.Legal) :
    Polish.Bundle t u p₀.M p₀.A p₀.B p₀.J x b.oldGates b.newGates := by
  have ord := a.place.order
  have low := a.place.lowerZone legal
  refine ⟨⟨low.1,by omega,a.room⟩,by omega,.inr ⟨by omega,by omega⟩,
    a.ctrl.start,a.ctrl.stop.trans ?_,a.ctrl.old,?_,Polish.list.twin a.copies,a.prior⟩
  · simpa [Proposal.newGates,ParityConnect.reserved] using a.place.last
  · simpa [Proposal.oldGates] using a.place.middle

theorem Resident.peeled (a : Resident t u b p₀ x) (legal : u.Legal)
    (r : Polish.Fence t u p₀.M p₀.A x y) : Resident t u b p₀ y := by
  have low := a.place.lowerZone legal
  exact a.move (fun _ l h _=>r.keep _ (by omega) h (by omega)) 
    (Nat.le_trans a.room r.alloc) (a.due.move r.value)

def normalize (a : Recipe .rect (2*l) (4*l+1)) := Polish.pivotReset a.tab ;;ₚ Polish.command a
def normalFee (a : Recipe .rect (2*l) (4*l+1)) (n g t j : Nat) :=
    Polish.pivotFee a.tab n g+Polish.fee a n t j

variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem normalizeRun (a : Recipe .rect (2*l) (4*l+1)) (legal : u.Legal) (ok : h.Contact sc u)
    (q : Done a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) :
    ∃ z s₂ j,Runs sc u (normalize a) y z (normalFee a u.n (count u) (h.board.old.length+2*h.board.new.length) j) ∧
      eval s₂=h.board.table ∧
      j*width u.n+FiveStore.width s₂≤2*(h.board.old.length+2*h.board.new.length) ∧
      Resident a.tab u h.board p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧
      Live a.tab u s₂ z ∧ z.value=y.value ∧ z.result=y.result := by
  obtain ⟨w,r,p',bank,live,val,res,_⟩ := reset legal ok q p
  obtain ⟨z,s₂,j,g,m,cost,keep,live'⟩ := Polish.cleanRun a ok (p'.bundle legal) live (FiveStore.initial_exact _)
  have low := p.place.lowerZone legal
  have step := p.place.mask
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  rw [zero,Nat.zero_add] at cost
  exact ⟨z,s₂,j,r.seq g,m,cost,p'.peeled legal keep, keep.banks bank (by omega) (by omega)
    (by omega),live',keep.value.trans val,keep.result.trans res⟩

#print axioms normalizeRun
end Trim
end PortGauge
