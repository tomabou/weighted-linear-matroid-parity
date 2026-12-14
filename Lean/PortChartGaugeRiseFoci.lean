import PortChartGaugeRiseBegin

/-! Resolve fixed address offsets by charged unary hops; the program has no dependence on n, k, or the current number of cuts. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}
def foci := (((runUp 23 30 1 12 ;;ₚ runUp 27 36 1 280) ;;ₚ runUp 28 36 1 55) ;;ₚ runUp 29 36 1 256)

def fociFee (N : Nat) := 615*N+12


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem fociRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N) :
    ∃ y, Runs sc u foci x y (fociFee N) ∧ Untouched x y 10 48 ∧
      (∀i,i≠11 ∧ i≠23 ∧ i≠27 ∧ i≠28 ∧ i≠29 → y.index i=x.index i) ∧
      y.index 23=x.index 30+12*N ∧
      y.index 27=x.index 36+280*N ∧
      y.index 28=x.index 36+55*N ∧
      y.index 29=x.index 36+256*N := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 23 30 1 12 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 27 36 1 280 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 28 36 1 55 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 29 36 1 256 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [dim] at p0 e0
  rw [e0.kept 1 (by decide) (by decide),dim] at p1 e1
  rw [e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p2 e2
  rw [e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p3 e3
  have h:=(((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame)
  refine ⟨y3,(((p0.seq p1).seq p2).seq p3).mono (by unfold fociFee;omega),
    ⟨fun _ l=>h.keep _ (by unfold guard;omega),h.field,h.val,h.res⟩,?_,?_,?_,?_,?_⟩
  · intro i l
    rw [e3.kept _ (by omega) (by omega),e2.kept _ (by omega) (by omega),e1.kept _ (by omega) (by omega),e0.kept _ (by omega) (by omega)]
  · rw [e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,Nat.mul_comm N 12]
  · rw [e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),Nat.mul_comm N 280]
  · rw [e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 55]
  · rw [e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 256]

structure Stage (x : Ctrl F P) (t : Table) (u : Input F P) (R V : Nat) (w : Books P) (k : Nat) : Prop
    extends Start x t u R V w where
  locator : x.index 23=V+12*physical u.n
  role : x.index 27=PortRole.bank u.n R
  tag : x.index 29=PortScanArena.mark u.n R
  tip : x.index 18=2*k

def fix := foci ;;ₚ block [.get 18 28]

theorem fixRun (sc : Scalars P) (p : Start x t u R V v₀)
    (saved : x.index (R+55*physical u.n)=2*k) (pos : 64≤physical u.n) :
    ∃y,Runs sc u fix x y (fociFee (physical u.n)+1) ∧
      Untouched x y 10 48 ∧ Stage y t u R V v₀ k := by
  obtain ⟨v,b,f,g,q,r,k',h⟩:=fociRun sc u p.dim
  rw [p.mine] at q
  rw [p.base] at r k' h
  let y:=setI v 18 (v.index (v.index 28))
  have c : Runs sc u (block [.get 18 28]) v y 1:=straight sc u v _
  have eq (i : Nat) (e : i≠18 ∧ i≠11 ∧ i≠23 ∧ i≠27 ∧ i≠28 ∧ i≠29) :
      y.index i=x.index i:=(set_ne _ _ e.1).trans (g _ e.2)
  refine ⟨y,b.seq c,⟨fun _ e=>eq _ (by omega),f.field,f.val,f.res⟩,
    ⟨⟨(eq _ (by decide)).trans p.dim,(eq _ (by decide)).trans p.mine,
      (eq _ (by decide)).trans p.base,(eq _ (by decide)).trans p.stop⟩,
      (eq _ (by decide)).trans p.roster,(eq _ (by decide)).trans p.fresh⟩,
    q,r,h,?_⟩
  unfold y;rw [set_eq,k',g _ (by omega),saved]

#print axioms fixRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
