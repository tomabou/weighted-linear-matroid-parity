import PortChartGaugeTrimRun
import PortChartGaugeRawRun
import PortTwinHarvest

/-! Raw physical boundary, kept separate from semantic phase reachability. Every required pointer, scratch gap, gate word, active label and per-cut charge is named. -/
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
   {resume : Nat} {w : Ctrl F P} {b : Proposal F (Lex P)}

structure Region where
  M : Nat
  A : Nat
  T : Nat
  C : Nat
  L : Nat
  B : Nat
  J : Nat
  E : Nat
  X : Nat
  Y : Nat
  V : Nat
  R : Nat
  D : Nat
  S : Nat
  U : Nat
  old : Nat

variable {p₀ : Region}

def charges (x : Ctrl F P) (q : Nat→Lex P) : Nat→List Nat→Prop
  | _, [] => True
  | j,k::ks => Deck.value x j=q k ∧ charges x q (j+7) ks

def ptrs (x : Ctrl F P) (N : Nat) : Nat→Nat→List Nat→Prop
  | _,_,[] => True
  | j,r,_::ks => x.index (j+3)=r ∧ ptrs x N (j+7) (r+N) ks

theorem charges.move {q₀ : Nat→Lex P} (a : charges x q₀ B ks) (f : y.value=x.value) :
    charges y q₀ B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih => exact ⟨by rw [Deck.value,f];exact a.1,ih a.2⟩

theorem ptrs.move (a : ptrs x N B R ks)
    (f : ∀i,B≤i → i<B+7*ks.length → y.index i=x.index i) :
    ptrs y N B R ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at f
    exact ⟨(f _ (by omega) (by omega)).trans a.1,ih a.2 (fun _ h l=>f _ (by omega) (by omega))⟩

theorem rawMove (a : Raw x X ys) (f : ∀i,X≤i → i<X+ys.length → y.index i=x.index i) :
    Raw y X ys := by
  induction ys generalizing X with
  | nil => trivial
  | cons i ys ih =>
    rw [List.length_cons] at f
    exact ⟨(f _ (by omega) (by omega)).trans a.1,ih a.2 (fun _ h l=>f _ (by omega) (by omega))⟩

variable [Field F] [DecidableEq F]

structure Placement (t : Table) (u : Input F P) (b : Proposal F (Lex P)) (z : Region) : Prop where
  queue : z.U=queueBase t u
  mask : z.M=queueBase t u+physical u.n
  lower : control t u.n+16≤z.T
  rows : z.C=z.T+4*(rack b).rows.length
  cols : z.L=z.C+4*(rack b).cols.length
  above : z.L≤z.B
  maps : z.T+2*physical u.n≤z.B
  middle : z.J=z.B+7*b.old.length
  last : z.E=z.J+7*b.new.length
  axes : z.E≤z.X
  split : z.Y=z.X+(rack b).rows.length
  close : z.V=z.Y+(rack b).cols.length
  peak : z.V≤z.R
  fit : z.R+physical u.n*(b.old++b.new).length≤z.A
  paid : z.E≤z.D
  oldPaid : z.old+2*physical u.n≤z.D
  safe : z.D+2*physical u.n≤z.S

theorem Placement.limit (a : Placement t u b p₀) :
    p₀.V=p₀.X+(rack b).axes.length := by
  change p₀.V=p₀.X+((rack b).rows++(rack b).cols).length
  rw [a.close,a.split,List.length_append];omega

theorem Placement.endAt (a : Placement t u b p₀) :
    p₀.E=p₀.B+7*(b.old++b.new).length := by
  rw [a.last,a.middle,List.length_append];omega

theorem Placement.endBound (a : Placement t u b p₀) : p₀.R≤p₀.A :=
  Nat.le_trans (Nat.le_add_right _ _) a.fit

theorem Placement.order (a : Placement t u b p₀) :
    control t u.n+16≤p₀.T ∧ p₀.T+2*physical u.n≤p₀.B ∧ p₀.B≤p₀.J ∧
    p₀.J≤p₀.E ∧ p₀.E≤p₀.X ∧ p₀.X≤p₀.V ∧ p₀.V≤p₀.R ∧ p₀.R≤p₀.A :=
  ⟨a.lower,a.maps,by rw [a.middle];omega,by rw [a.last];omega,a.axes,by rw [a.limit];omega,a.peak,a.endBound⟩

abbrev Words (x : Ctrl F P) (Z : Nat) (p : Region) :=
  Item x Z p.J p.E p.B p.M p.T p.C p.L p.X p.Y p.V p.D p.S p.U

structure Resident (t : Table) (u : Input F P) (b : Proposal F (Lex P)) (z : Region)
    (x : Ctrl F P) : Prop where
  place : Placement t u b z
  room : z.A≤x.index (header t+1)
  ctrl : Words x (control t u.n) z
  old : x.index (control t u.n+15)=z.old
  raw : Raw x z.X (rack b).axes
  prior : Polish.list (physical u.n) z.M z.A x z.B b.oldGates
  copies : PortTwin.cards (physical u.n) z.M z.A x (b.tags b.matching) b.matching z.J b.newGates
  addr : ptrs x (physical u.n) z.B z.R (b.old++b.new)
  due : charges x b.p z.B (b.old++b.new)

#print axioms Placement.order
end Trim
end PortGauge
