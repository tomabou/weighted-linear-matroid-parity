import PortChartGaugeTrimPublish

/-! In-place dead-mask trim and dispatch-register publication generate a live RawBoard. No dead masks, axis tuples or donor scores are supplied. -/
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

open Polish (Silent)
open PortChart.Exit.Reopen.Gauge.Device (RawBoard start)
open Form (Ranges)

structure Shield (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P) : Prop where
  base : x.index (header t+1)≤y.index (header t+1)
  keep : ∀i,key t u.n+2≤i → i<p.T → i<p.M ∨ p.M+physical u.n≤i → y.index i=x.index i
  result : y.result=x.result

theorem Shield.thenShield (a : Shield t u p₀ x y) (b : Shield t u p₀ y z) :
    Shield t u p₀ x z :=
  ⟨Nat.le_trans a.base b.base,fun _ l h s=>(b.keep _ l h s).trans (a.keep _ l h s),
    b.result.trans a.result⟩

variable [Field F] [DecidableEq F]

theorem Shield.banks (f : Shield t u p₀ x y) (a : Placement t u b p₀) (legal : u.Legal)
    (b₀ : Banks t u d₀ S₀ x) : Banks t u d₀ S₀ y := by
  have o := a.order
  have g := a.lowerZone legal
  have m := a.mask
  exact Polish.bankMove b₀ (fun _ l h z=>f.keep _ l (by omega) (by omega)) f.base

variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

def deliver (t : Table) := cmd t ;;ₚ publish t
def debit (n v c : Nat) := bill n v c+(decodeFee n+2)

theorem deliverRun (legal : u.Legal) (ok : h.Contact sc u)
    (p : Resident t u h.board p₀ x) (live : Live t u s x)
    (bound : ∀i∈(rack h.board).axes,i<physical u.n) (eq : eval s=h.board.table)
    (signed : ∀i∈(rack h.board).axes,Cache.raw x p₀.D i=(reserve h.board).p i) :
    ∃ y,Runs sc u (deliver t) x y (debit u.n (rack h.board).axes.length (h.board.old++h.board.new).length) ∧
      RawBoard t u h p₀.M p₀.A p₀.S p₀.D p₀.T p₀.C p₀.L p₀.B p₀.E p₀.X y s ∧
      Shield t u p₀ x y ∧ y.value=x.value ∧ y.field=x.field := by
  have g := p.place
  have low := g.lowerZone legal
  have area := g.order
  have floor := Deck.floor t u.n
  have ceil := ceiling t
  have keyEq := Deck.span t u.n
  have c := p.cards
  rw [ok.annotation.gates] at c
  obtain ⟨z,q,f,ys⟩ := run sc u live.live.factors.dim p.ctrl (by omega) (by omega) g.endAt
    g.axes g.limit g.peak p.raw (p.masks ok)
  have live' := f.live live (by omega) (by omega) (Nat.le_add_right _ _) (Nat.le_trans g.fit p.room)
  have intake : Words z (control t u.n) p₀ :=
    held p.ctrl (fun _ lo hi=>f.keep _ (by omega) (by omega) (by omega))
  obtain ⟨y,r,pass,d⟩ := publishRun sc t u live'.live.factors.dim g intake
  have keep (i : Nat) (l : 49≤i) (m : i<p₀.M ∨ p₀.M+physical u.n≤i) (h : i<p₀.R) :
      y.index i=x.index i :=
    (pass.same _ (by omega)).trans (f.keep _ l m (.inl h))
  have old (i : Nat) (l : p₀.B≤i) (h : i<p₀.R) : y.index i=x.index i :=
    keep _ (by omega) (by omega) h
  have last := g.endAt
  have close := g.limit
  have fixed := (headers c).keep (y:=y) (fun _ l h=>old _ l (by omega))
  have masks := ys.keep (y:=y) (fun _ e=>pass.same _ (by omega))
  have paid := pass.val.trans f.value
  have hi := g.safe
  have above := g.paid
  have data := booklet ok ok.annotation.all.subset fixed masks (p.due.move paid) (by omega)
    (Nat.le_of_eq g.endAt.symm) (by omega) g.fit (S:=p₀.S) (by omega)
  have gap := p.bundle legal
  have shield : Shield t u p₀ x y :=
    ⟨Nat.le_of_eq (keep _ (by omega) (by omega) (by omega)).symm,
      fun _ l h e=>keep _ (by omega) e (by omega),pass.res.trans f.result⟩
  have rgs : Ranges t u (rack h.board) (reserve h.board) h.board.old h.board.new
      y p₀.M p₀.A p₀.S p₀.D p₀.T p₀.C p₀.L p₀.B (start h p₀.B) p₀.E p₀.X :=
    ⟨⟨gap.gap.lo,gap.gap.hi,Nat.le_trans p.room shield.base⟩,d.bills,d.dst,d.rows,d.cols,d.limit,
      d.suffix.trans g.middle,d.src,by omega,g.rows,g.cols,g.above,rfl,
      by rw [start,←g.middle];exact g.last.symm,g.axes,by omega,
      rawMove p.raw (fun _ l h=>old _ (by omega) (by omega)),data⟩
  refine ⟨y,q.seq r,⟨rgs,pass.live live',bound,?_,?_⟩,shield,paid,pass.field.trans f.field⟩
  · rw [eq];intro i _ j _;rfl
  intro i m
  rw [Cache.raw,Deck.value,paid];exact signed _ m

#print axioms deliverRun
end Trim
end PortGauge
