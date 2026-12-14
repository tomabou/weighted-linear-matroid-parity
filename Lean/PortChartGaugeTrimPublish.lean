import PortChartGaugeTrimReset
import PortChartGaugeRawRun

/-! Publish the high-bank words to the actual raw gauge command, restoring both the active axis cursor and the zero cache sentinel. -/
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

structure Entries (t : Table) (u : Input F P) (p : Region) (x : Ctrl F P) (ks : List Nat) : Prop where
  bills : Cache.Inputs x (physical u.n) p.S p.D p.B ks
  dst : x.index 22=p.M
  rows : x.index 23=p.T
  cols : x.index 24=p.C
  limit : x.index 25=p.L
  suffix : x.index 26=p.J
  src : x.index 10=p.X

def publish (t : Table) := decode t ;;ₚ block [.mov 10 19,.lit 20 0]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem publishRun (sc : Scalars P) (t : Table) (u : Input F P)
    (dim : x.index 1=physical u.n) (p : Placement t u b p₀)
    (a : Words x (control t u.n) p₀) :
    ∃ y,Runs sc u (publish t) x y (decodeFee u.n+2) ∧ Silent x y ∧
      Entries t u p₀ y (b.old++b.new) := by
  obtain ⟨v,g,f,d⟩ := decodeRun sc t u dim a
  let w := setI v 10 (v.index 19)
  let y := setI w 20 0
  have h : Runs sc u (block [.mov 10 19,.lit 20 0]) v y 2 := straight sc u v _
  have same (i : Nat) (a₁ : i≠10) (a₂ : i≠20) : y.index i=v.index i :=
    (set_ne _ _ a₂).trans (set_ne _ _ a₁)
  have ff : Silent x y :=
    ⟨fun i l=>(same i (by omega) (by omega)).trans (f.same _ (by omega)),f.field,f.val,f.res⟩
  exact ⟨y,g.seq h,ff,⟨⟨⟨(ff.same _ (by decide)).trans dim,(same _ (by decide) (by decide)).trans d.signed,
    (same _ (by decide) (by decide)).trans d.cache,
    (same _ (by decide) (by decide)).trans (d.stop.trans p.endAt),set_eq ..⟩,
    (same _ (by decide) (by decide)).trans d.old,p.safe⟩,
    (same _ (by decide) (by decide)).trans d.mask,
    (same _ (by decide) (by decide)).trans d.rows,
    (same _ (by decide) (by decide)).trans d.cols,
    (same _ (by decide) (by decide)).trans d.boundary,
    (same _ (by decide) (by decide)).trans d.start,
    (set_ne _ _ (by decide : 10≠20)).trans ((set_eq ..).trans d.labels)⟩⟩

#print axioms publishRun
end Trim
end PortGauge
