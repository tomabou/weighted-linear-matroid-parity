import PortChartGaugeYardLog
import PortShadowScore

/-! Concrete logger shape. Every newly touched gate records the very donor chosen in the live rank-update code, not a recomputed final-state choice. -/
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

open PortChart.Exit.Reopen.Gauge (traverse)
open PortChart.Exit.Reopen.Gauge.Heritage (selector)

open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

namespace LogCmd

def advance := Replay.many 30 7 ;;ₚ block [.inc 31]
def align := loop (.le 41 30) advance
def initial (t : Table) :=
  ((((Deck.steer t ;;ₚ Reroll.seek t) ;;ₚ Reroll.takeWord 0 30) ;;ₚ
    Reroll.takeWord 17 31) ;;ₚ Replay.many 30 7)
def emit (d : Nat) := block [.mov 32 d,.inc 32,.save 31 32]
def write := fork (.le 28 29) (emit 23) (emit 22)
def annotate (t : Table) := (initial t ;;ₚ align) ;;ₚ write
def act (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Seek.cmd a.tab ;;ₚ (annotate a.tab ;;ₚ PortGauge.cmd a)
def body (a : Recipe .rect (2*l) (4*l+1)) :=
  (Deck.prepare ;;ₚ act a) ;;ₚ Deck.steer a.tab
def repeatCmd (a : Recipe .rect (2*l) (4*l+1)) := loop (.le 42 41) (body a)
def full (a : Recipe .rect (2*l) (4*l+1)) := Deck.steer a.tab ;;ₚ repeatCmd a
def drive (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Cache.cmd ;;ₚ full a
def fromRaw (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Form.cmd a.tab ;;ₚ drive a
end LogCmd

def record (a : Recipe .rect (2*l) (4*l+1)) :=
  PortSignInstall.cmd a.tab ;;ₚ deliver a.tab ;;ₚ LogCmd.fromRaw a

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


def Recorded (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (u : Input F P)
    (h : Harvest F P) (p₀ : Region) (x : Ctrl F P) (s : Store F)
    (routes : Nat→List Nat) (c₀ deg : Nat) : Prop :=
    ∃ y s₂ j,Runs sc u (record a) x y
      (gaugeFee a u.n c₀ deg h.board.new.length j+200*physical u.n*physical u.n) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A y s₂ p₀.E [] ∧
      Last a.tab u h p₀ y ∧ Shield a.tab u p₀ x y ∧
      (∀i,p₀.E≤i → i<p₀.R → y.index i=x.index i) ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h y ∧ Logged h p₀.A y

omit [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem Logged.move (q : Logged h A x) (size : h.board.new.length≤N)
    (f : ∀i,A≤i→i<A+N→y.index i=x.index i) : Logged h A y :=
  q.keep (fun _ l r=>f _ l (by omega))

#print axioms Logged.move
end Trim
end PortGauge
