import PortMaskAxis
import PortChartGaugeTrimResume

/-! Transport a physically generated axis/ledger frame across the donor-classifier, charged copy and returned full pivot list. -/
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

open PortTwin.Masks (Axial gatesLength)
open PortTwin.Seed (Arrival scratch)
open PortCopyWalk (Still)
variable {x₀ : Ctrl F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

omit [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem port (legal : u.Legal) (p : Axial t u h p₀ x xs)
    (above : ∀i,extent t u+physical u.n≤i → x₀.index i=x.index i)
    (val : x₀.value=x.value)
    (a : Arrival t u s p₀.A p₀.J x₀ y h)
    (pins : ptrs y (physical u.n) p₀.J (p₀.R+physical u.n*h.board.old.length) h.board.new)
    (sl : Still t u y z p₀.A) :
    Resident t u h.board p₀ z ∧ Backup.Linked (physical u.n) p₀ z h.board ∧ z.value=x.value := by
  have area := p.place.order
  have low := p.place.lowerZone legal
  have pos := p.place.mask
  have middle := p.place.middle
  have last := p.place.last
  have lim := p.place.limit
  have net := p.place.fit
  have w := gatesLength h.board
  rw [List.length_append,Nat.mul_add] at net
  have net₀ : p₀.R+physical u.n*h.board.oldGates.length≤p₀.A := by rw [w.1];omega
  have bot := PortTwin.Seed.bottom t u.n
  have keep (i : Nat) (l : control t u.n≤i) (hi : i<p₀.A)
      (a₁ : i≠control t u.n+13) (a₂ : i<p₀.J ∨ p₀.E≤i) :
      y.index i=x.index i :=
    (a.preserve i (by omega) hi (by omega) a₁ (by omega)).trans (above _ (by omega))
  have prior := p.laid.prior.keep (y:=y)
    (fun _ l e=>keep _ (by omega) (by omega) (by omega) (by omega))
    (fun _ l e=>keep _ (by omega) (by omega) (by omega) (by omega))
  have old := prior.polish (A:=p₀.A) (by omega) (by omega) (by omega)
  have oldPtr := prior.address w.1
  have address := Form.mergePtrs oldPtr (by rw [←middle];exact pins)
  have eq : scratch t u=p₀.M := pos.symm
  have cards := a.site.deck
  rw [eq] at cards
  have paid := a.value.trans val
  have start : Resident t u h.board p₀ y :=
    ⟨p.place,a.site.gap.top,
      held p.words (fun _ l hi=>keep _ l (by omega) (by omega) (by omega)),
      (keep _ (by omega) (by omega) (by omega) (by omega)).trans p.old,
      rawMove p.raw (fun _ l hi=>keep _ (by omega) (by omega) (by omega) (by omega)),
      old,cards,address,p.due.move paid⟩
  refine ⟨start.imported legal sl,p.link.move ?_,sl.value.trans paid⟩
  intro i l r
  have bk := p.backup
  unfold Backup.base at l r
  unfold Backup.room at bk
  exact (sl.keep _ (by omega) (by omega)).trans (keep _ (by omega) (by omega) (by omega) (by omega))

#print axioms port
end Trim
end PortGauge
