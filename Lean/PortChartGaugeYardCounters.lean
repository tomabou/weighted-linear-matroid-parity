import PortChartGaugeYardRoster
import PortChartGaugeYardDigits

/-! Complete all dynamic pointers from the three actual cursors left at the old and new card boundaries. -/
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

structure Counted (t : Table) (u : Input F P) (R i j : Nat) (x : Ctrl F P) : Prop extends
    Fixed t u R x where
  amount : x.index 30=i+j
  stopOld : x.index 33=roof u.n R+4*physical u.n+7*i
  stopAll : x.index 34=roof u.n R+4*physical u.n+7*i+7*j

structure Staged (t : Table) (u : Input F P) (p : Region) (x : Ctrl F P) : Prop where
  first : x.index 24=p.T
  bills : x.index 25=p.B
  axes : x.index 26=p.X
  masks : x.index 27=p.R
  queue : x.index 28=p.U
  scratch : x.index 29=p.M
  middle : x.index 33=p.J
  stop : x.index 34=p.E
  target : x.index 35=control t u.n
  cols : x.index 38=p.C
  total : x.index 39=p.L
  alt : x.index 40=p.Y
  tail : x.index 41=p.V
  signed : x.index 26=p.D
  cache : x.index 27=p.S
def lengths := runUp 36 31 30 1 ;;ₚ runUp 37 36 32 2 ;;ₚ runUp 38 24 36 4 ;;ₚ runUp 39 38 37 4 ;;ₚ runUp 40 26 36 1 ;;ₚ runUp 41 40 37 1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem lengthsRun (ok : h.Contact sc u) (even : u.m%2=0)
    (short : (rack h.board).axes.length≤physical u.n)
    (old : Counted t u R h.board.old.length h.board.new.length x) :
    ∃ y,Runs sc u lengths x y (31*physical u.n+18) ∧ Same x y ∧
      Staged t u (allocate t u R h.board) y := by
  obtain ⟨rows,cols⟩:=digits ok even
  rw [List.length_append] at rows cols
  change ((rack h.board).rows++(rack h.board).cols).length≤physical u.n at short
  rw [List.length_append] at short
  obtain ⟨z₁,p0,m0⟩ := runUpRun sc u x 36 31 30 1
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨z₂,p1,m1⟩ := runUpRun sc u z₁ 37 36 32 2
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨z₃,p2,m2⟩ := runUpRun sc u z₂ 38 24 36 4
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨z₄,p3,m3⟩ := runUpRun sc u z₃ 39 38 37 4
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨z₅,p4,m4⟩ := runUpRun sc u z₄ 40 26 36 1
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨z₆,p5,m5⟩ := runUpRun sc u z₅ 41 40 37 1
    (by decide) (by unfold guard;omega) (by decide) (by decide)
  have a : z₁.index 36=(rack h.board).rows.length := by
    rw [m0.out,old.rank,old.amount,rows];omega
  have b : z₂.index 37=(rack h.board).cols.length := by
    rw [m1.out,a,m0.kept _ (by decide) (by decide),old.pairs,cols,rows];omega
  have c : z₃.index 38=roof u.n R+4*(rack h.board).rows.length := by
    rw [m2.out,m1.kept 24 (by decide) (by decide),m0.kept 24 (by decide) (by decide),old.first,m1.kept 36 (by decide) (by decide),a];omega
  have d : z₄.index 39=z₃.index 38+4*(rack h.board).cols.length := by
    rw [m3.out,m2.kept 37 (by decide) (by decide),b];omega
  have e : z₅.index 40=roof u.n R+8*physical u.n+(rack h.board).rows.length := by
    rw [m4.out,m3.kept 26 (by decide) (by decide),m2.kept 26 (by decide) (by decide),m1.kept 26 (by decide) (by decide),m0.kept 26 (by decide) (by decide),old.axes,
      m3.kept 36 (by decide) (by decide),m2.kept 36 (by decide) (by decide),
      m1.kept 36 (by decide) (by decide),a];omega
  have f : z₆.index 41=z₅.index 40+(rack h.board).cols.length := by
    rw [m5.out,m4.kept 37 (by decide) (by decide),m3.kept 37 (by decide) (by decide),
      m2.kept 37 (by decide) (by decide),b,Nat.mul_one]
  refine ⟨z₆,(p0.seq (p1.seq (p2.seq (p3.seq (p4.seq p5))))).mono ?_,
    m0.toSame.trans (m1.toSame.trans (m2.toSame.trans (m3.toSame.trans
      (m4.toSame.trans m5.toSame)))),?_⟩
  · rw [old.amount,m0.kept 32 (by decide) (by decide),old.pairs,
      m1.kept 36 (by decide) (by decide),a,m2.kept 37 (by decide) (by decide),b,
      m3.kept 36 (by decide) (by decide),m2.kept 36 (by decide) (by decide),
      m1.kept 36 (by decide) (by decide),a,m4.kept 37 (by decide) (by decide),
      m3.kept 37 (by decide) (by decide),m2.kept 37 (by decide) (by decide),b]
    omega
  unfold allocate layout
  dsimp only
  constructor <;> try dsimp only
  · rw [m5.kept 24 (by decide) (by decide),m4.kept 24 (by decide) (by decide),m3.kept 24 (by decide) (by decide),m2.kept 24 (by decide) (by decide),m1.kept 24 (by decide) (by decide),m0.kept 24 (by decide) (by decide),old.first]
  · rw [m5.kept 25 (by decide) (by decide),m4.kept 25 (by decide) (by decide),m3.kept 25 (by decide) (by decide),m2.kept 25 (by decide) (by decide),m1.kept 25 (by decide) (by decide),m0.kept 25 (by decide) (by decide),old.bills]
  · rw [m5.kept 26 (by decide) (by decide),m4.kept 26 (by decide) (by decide),m3.kept 26 (by decide) (by decide),m2.kept 26 (by decide) (by decide),m1.kept 26 (by decide) (by decide),m0.kept 26 (by decide) (by decide),old.axes]
    omega
  · rw [m5.kept 27 (by decide) (by decide),m4.kept 27 (by decide) (by decide),m3.kept 27 (by decide) (by decide),m2.kept 27 (by decide) (by decide),m1.kept 27 (by decide) (by decide),m0.kept 27 (by decide) (by decide),old.masks]
    omega
  · rw [m5.kept 28 (by decide) (by decide),m4.kept 28 (by decide) (by decide),m3.kept 28 (by decide) (by decide),m2.kept 28 (by decide) (by decide),m1.kept 28 (by decide) (by decide),m0.kept 28 (by decide) (by decide),old.queue]
  · rw [m5.kept 29 (by decide) (by decide),m4.kept 29 (by decide) (by decide),m3.kept 29 (by decide) (by decide),m2.kept 29 (by decide) (by decide),m1.kept 29 (by decide) (by decide),m0.kept 29 (by decide) (by decide),old.scratch]
  · rw [m5.kept 33 (by decide) (by decide),m4.kept 33 (by decide) (by decide),m3.kept 33 (by decide) (by decide),m2.kept 33 (by decide) (by decide),m1.kept 33 (by decide) (by decide),m0.kept 33 (by decide) (by decide),old.stopOld]
  · rw [m5.kept 34 (by decide) (by decide),m4.kept 34 (by decide) (by decide),m3.kept 34 (by decide) (by decide),m2.kept 34 (by decide) (by decide),m1.kept 34 (by decide) (by decide),m0.kept 34 (by decide) (by decide),old.stopAll]
  · rw [m5.kept 35 (by decide) (by decide),m4.kept 35 (by decide) (by decide),m3.kept 35 (by decide) (by decide),m2.kept 35 (by decide) (by decide),m1.kept 35 (by decide) (by decide),m0.kept 35 (by decide) (by decide),old.target]
  · rw [m5.kept 38 (by decide) (by decide),m4.kept 38 (by decide) (by decide),m3.kept 38 (by decide) (by decide),c]
  · rw [m5.kept 39 (by decide) (by decide),m4.kept 39 (by decide) (by decide),d,c]
  · rw [m5.kept 40 (by decide) (by decide),e]
    omega
  · rw [f,e]
    omega
  · rw [m5.kept 26 (by decide) (by decide),m4.kept 26 (by decide) (by decide),m3.kept 26 (by decide) (by decide),m2.kept 26 (by decide) (by decide),m1.kept 26 (by decide) (by decide),m0.kept 26 (by decide) (by decide),old.axes]
    omega
  · rw [m5.kept 27 (by decide) (by decide),m4.kept 27 (by decide) (by decide),m3.kept 27 (by decide) (by decide),m2.kept 27 (by decide) (by decide),m1.kept 27 (by decide) (by decide),m0.kept 27 (by decide) (by decide),old.masks]
    omega

#print axioms lengthsRun

end Yard
end Trim
end PortGauge
