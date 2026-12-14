import PortChartGaugeTrimPinned

/-! Retain fresh charges, raw post axes, addresses, mode and tip for every active cut after the gauge transaction. -/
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

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

theorem storedBook {v₀ : Exit.Books P}
    (a : Booklet x N S E A v₀ B ks)
    (f : ∀i,B≤i → i<A → y.index i=x.index i)
    (v : ∀i,i+2≤S → Deck.value y i=Deck.value x i)
    (e : B+7*ks.length≤E) (r : E≤A) :
    Booklet y N S E A v₀ B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at e
    have g := a.1
    have eq := f (B+3) (by omega) (by omega)
    have d := g.first
    have l := g.last
    refine ⟨⟨⟨g.base.low,g.base.top,(v _ g.base.top).trans g.base.pay,
      by rw [eq];exact g.base.addr,?_⟩,(f _ (by omega) (by omega)).trans g.pivot,
      (f _ (by omega) (by omega)).trans g.mode,by rw [eq];exact d,by rw [eq];exact l⟩,
      ih a.2 (fun _ u h=>f _ (by omega) h) (by omega)⟩
    intro i m
    rw [eq,f _ (by omega) (by omega),g.base.data _ m]


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


structure Last (t : Table) (u : Input F P) (h : Harvest F P) (p : Region) (y : Ctrl F P) : Prop where
  place : Placement t u h.board p
  room : p.A≤y.index (header t+1)
  ctrl : Words y (control t u.n) p
  old : y.index (control t u.n+15)=p.old
  raw : Raw y p.X (rack h.board).axes
  book : Booklet y (physical u.n) p.S p.E p.A (reserve h.board) p.B (h.board.old++h.board.new)
  addr : ptrs y (physical u.n) p.B p.R (h.board.old++h.board.new)
  signed : ∀i∈(rack h.board).axes, Cache.raw y p.D i=(reserve h.board).p i

omit [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem keepLast (legal : u.Legal)
    (p : Resident t u h.board p₀ x)
    (d : RawBoard t u h p₀.M p₀.A p₀.S p₀.D p₀.T p₀.C p₀.L p₀.B p₀.E p₀.X z s)
    (f : Shield t u p₀ x z) (g : ∀i,p₀.E≤i → i<p₀.R → z.index i=x.index i)
    (c : Compiled t u z w p₀.T p₀.L (start h p₀.B) p₀.E)
    (book : Booklet w (physical u.n) p₀.S p₀.E p₀.A (reserve h.board)
      p₀.B (h.board.old++h.board.new))
    (addr : ptrs w (physical u.n) p₀.B p₀.R (h.board.old++h.board.new))
    {m : Ctrl F P} (e : Cache.Frame w m p₀.S (physical u.n))
    (r : Guard t u p₀.M p₀.A m y) :
    Last t u h p₀ y ∧ Shield t u p₀ x y ∧ ∀i,p₀.E≤i → i<p₀.R → y.index i=x.index i := by
  have a := p.place
  have order := a.order
  have low := a.lowerZone legal
  have floor := Deck.floor t u.n
  have hd := ceiling t
  have keyEq := Deck.span t u.n
  have split : p₀.J=start h p₀.B := a.middle
  rw [←split] at c
  have top : w.index (header t+1)=z.index (header t+1) := by
    obtain ⟨v,q,f₁,f₂,f₃⟩ := c.patch
    exact (f₃.high (by omega) (by omega)).trans ((f₂.high (by omega) (by omega)).trans
      (f₁.high (by omega) (by omega)))
  have v : w.value=z.value := by
    obtain ⟨_,_,f₁,f₂,f₃⟩ := c.patch
    exact f₃.val.trans (f₂.val.trans f₁.val)
  have res : w.result=z.result := by
    obtain ⟨_,_,f₁,f₂,f₃⟩ := c.patch
    exact f₃.result.trans (f₂.result.trans f₁.result)
  have keep (i : Nat) (l : key t u.n+2≤i) (h : i<p₀.A)
      (b : i<p₀.M ∨ p₀.M+physical u.n≤i) : y.index i=w.index i :=
    (r.keep _ (by omega) h b).trans (e.ix _ (by unfold Cache.fixed;omega))
  have base : z.index (header t+1)≤y.index (header t+1) := by
    rw [←top,←e.ix (header t+1) (by unfold Cache.fixed;omega)]
    exact r.alloc
  have shield : Shield t u p₀ x y := f.thenShield
    ⟨base,fun _ l h b=>(keep _ l (by omega) b).trans (c.outside _ l (by omega) (by omega)),
     r.result.trans (e.result.trans res)⟩
  have atLeast (i : Nat) (l : p₀.B≤i) (h : i<p₀.A) : y.index i=w.index i :=
    keep _ (by omega) h (by omega)
  have cap := a.above
  have stays (i : Nat) (l : p₀.E≤i) (h : i<p₀.R) : y.index i=x.index i :=
    (atLeast _ (by omega) (by omega)).trans ((c.outside _ (by omega) (by omega)
      (by omega)).trans (g _ l h))
  have val (i : Nat) (m : i+2≤p₀.S) : Deck.value y i=Deck.value w i := by
    have same := e.before m
    rw [Deck.value,r.value];exact same
  have endAt := a.endAt
  have last := a.limit
  refine ⟨⟨a,Nat.le_trans p.room shield.base,
    held p.ctrl (fun _ l h=>shield.keep _ (by omega) (by omega) (by omega)),
    (shield.keep _ (by omega) (by omega) (by omega)).trans p.old,
    rawMove p.raw (fun _ l h=>stays _ (by omega) (by omega)),
    storedBook book atLeast val (by omega) (by omega),
    addr.move (fun _ l h=>atLeast _ l (by omega)),?_⟩,shield,stays⟩
  intro i mi
  have small := d.size _ mi
  have sep := a.safe
  rw [Cache.raw,val _ (by omega),Deck.value,v]
  exact d.signed i mi

#print axioms keepLast
end Trim
end PortGauge
