import PortChartGaugeBackupPass
import PortMaskWindow

/-! The precise key stream and physical opposite labels are extracted respectively from the incoming mask drafts and the fully installed old/new gate records. -/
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

namespace Backup
open Reroll (seek seekRun seekFee takeWord controlFloor)
variable {a₀ : Nat} {ds : List Nat} {o : Nat}

open PortTwin.Masks (Geometry Laid drafts)
open PortChart.Exit (Books)
variable {book : Books P} {gs : List (Gate Nat)}

def room (N : Nat) (p : Region) (n : Nat) := p.X+N+2*n≤p.R

def base (N : Nat) (p : Region) := p.X+N

def Keys (N : Nat) (p : Region) (x : Ctrl F P) (ks : List Nat) :=
  tape x 2 0 (base N p) ks

def Linked (N : Nat) (p : Region) (x : Ctrl F P) (b : Proposal F (Lex P)) :=
  Keys N p x (b.old++b.new) ∧ tape x 2 1 (base N p) (b.gates.map PortTwin.bud)

theorem Frame.outside (f : Frame x y (base N p₀) (base N p₀+2*n))
    (sep : p₀.E≤p₀.X) (bound : room N p₀ n)
    (i : Nat) (l : 49≤i) (s : i<p₀.E ∨ p₀.R≤i) : y.index i=x.index i := by
  unfold room at bound
  exact f.ix i (.inr (.inr l)) (by unfold base;omega)

theorem inputs (a : drafts N n book x B R ks) : tape x 7 0 B ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih => exact ⟨a.1.key,ih a.2⟩

theorem covered (a : Polish.list N M A x B gs) :
    tape x 7 1 B (gs.map PortTwin.bud) := by
  induction gs generalizing B with
  | nil => trivial
  | cons g gs ih => exact ⟨a.1.bud,ih a.2⟩

theorem Linked.move (p : Linked N p₀ x b)
    (fixed : ∀i,base N p₀≤i → i<base N p₀+2*(b.old++b.new).length →
      y.index i=x.index i) : Linked N p₀ y b := by
  refine ⟨p.1.move (by decide) fixed,p.2.move (by decide) ?_⟩
  rw [List.length_map,(PortTwin.Masks.gatesLength b).2.2]
  exact fixed


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem keysRun (sc : Scalars P) (p : Geometry t u h p₀ x)
    (bound : room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (cmd t 0) x y (bill u.n (h.board.old++h.board.new).length) ∧
      Frame x y (base (physical u.n) p₀) (base (physical u.n) p₀+2*(h.board.old++h.board.new).length) ∧
      Geometry t u h p₀ y ∧ Keys (physical u.n) p₀ y (h.board.old++h.board.new) := by
  have hd := ceiling t
  have lo := controlFloor t u.n
  have g := p.place.order
  obtain ⟨y,r,z⟩ := run sc t u (by decide) dim p.ctrl p.place.endAt (by omega)
    p.place.axes (inputs p.masks)
  have f : Frame x y (base (physical u.n) p₀)
      (base (physical u.n) p₀+2*(h.board.old++h.board.new).length) := z.frame
  exact ⟨y,r,f,p.keep (fun _ l _ b=>f.outside p.place.axes bound _ (by omega) b),z.data⟩

omit [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem budsRun (sc : Scalars P) (legal : u.Legal) (p : Laid (physical u.n) p₀ b x)
    (place : Placement t u b p₀) (bound : room (physical u.n) p₀ (b.old++b.new).length)
    (ctrl : Words x (control t u.n) p₀) (dim : x.index 1=physical u.n)
    (keys : Keys (physical u.n) p₀ x (b.old++b.new)) :
    ∃y,Runs sc u (cmd t 1) x y (bill u.n (b.old++b.new).length) ∧
      Frame x y (base (physical u.n) p₀) (base (physical u.n) p₀+2*(b.old++b.new).length) ∧
      Laid (physical u.n) p₀ b y ∧ Linked (physical u.n) p₀ y b := by
  have lo := controlFloor t u.n
  have low := place.lowerZone legal
  have g := place.order
  have cards := p.polish place (by omega)
  have eq : (b.gates.map PortTwin.bud).length=(b.old++b.new).length := by
    rw [List.length_map,(PortTwin.Masks.gatesLength b).2.2]
  have n : p₀.E=p₀.B+7*(b.gates.map PortTwin.bud).length := by rw [eq];exact place.endAt
  obtain ⟨y,r,z⟩ := run sc t u (by decide) dim ctrl n (by omega) place.axes (covered cards)
  rw [eq] at r
  have f := z.frame
  have keep := z.retain
  rw [eq] at f keep
  have high : Frame x y (base (physical u.n) p₀)
      (base (physical u.n) p₀+2*(b.old++b.new).length) := f
  have first : tape x 2 (1-1) (base (physical u.n) p₀) (b.old++b.new) := keys
  exact ⟨y,r,high,p.keep place (fun _ l _ b=>high.outside place.axes bound _ (by omega) b),
    first.unchanged (o:=1) keep,z.data⟩

#print axioms keysRun
#print axioms budsRun

end Backup
end Trim
end PortGauge
