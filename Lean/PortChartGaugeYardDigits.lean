import PortChartGaugeYardGrow

/-! Two physical counters suffice for post-exchange row and column lengths. No pivot permutation, rank oracle, or sorted output is read by this stage. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

open PortController (grand fullLabels totalColumns)
open ForestLine.Executable (Shelf)
theorem digits (ok : h.Contact sc u) (even : u.m%2=0) :
    (rack h.board).rows.length=u.m+(h.board.old++h.board.new).length ∧
    (rack h.board).cols.length=u.m+(h.board.old++h.board.new).length+2*count u := by
  have a := (PortChart.Exit.rackRows h.board).length_eq
  have b := (PortChart.Exit.rackCols h.board).length_eq
  have c := congrArg List.length ok.annotation.labels.rows
  have d := congrArg List.length ok.annotation.labels.cols
  have e := ok.capital.basis.1
  have g := ok.part.length_eq
  rw [PortChart.Exit.graph,fullLabels u even,←totalColumns u even,grand] at g
  simp only [Proposal.rows,Proposal.cols,Proposal.T,Proposal.C,Proposal.newGates,
    ParityConnect.reserved,List.length_append,List.length_map,Input.rows,List.length_range] at a b c d e g ⊢
  omega

theorem enough (ok : h.Contact sc u) (even : u.m%2=0)
    (short : (rack h.board).axes.length≤physical u.n) :
    2*(h.board.old++h.board.new).length≤physical u.n := by
  change ((rack h.board).rows++(rack h.board).cols).length≤physical u.n at short
  rw [List.length_append,(digits ok even).1,(digits ok even).2] at short
  omega

theorem fitting (ok : h.Contact sc u) (even : u.m%2=0)
    (lo : control t u.n+17≤R) (short : (rack h.board).axes.length≤physical u.n) (pos : 0<u.n) :
    Fenced t u R h.board (allocate t u R h.board) :=
  allot pos lo short (enough ok even short)

#print axioms digits
#print axioms fitting

end Yard
end Trim
end PortGauge
