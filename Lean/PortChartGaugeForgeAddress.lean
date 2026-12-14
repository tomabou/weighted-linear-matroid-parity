import PortChartGaugeForgeRound
import PortChartGaugeForgeCopy

/-! Fixed linear cursor setup for complete rematerialization of a mark registry. Operands are only the scan arena, dimension, and persistent registry header. -/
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
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false

namespace Forge
open PortArm (Slots)
open PortRoster.Stem (encode)
variable {func : Nat→Nat}
def points := (((((((runUp 37 36 1 258 ;;ₚ runUp 38 30 1 14) ;;ₚ runUp 41 36 1 262) ;;ₚ runUp 42 36 1 256) ;;ₚ runUp 43 36 1 280) ;;ₚ runUp 34 36 1 265) ;;ₚ runUp 32 30 1 15) ;;ₚ runUp 29 36 1 264)

def pointsFee (N : Nat) := 1638*N+24


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem pointsRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N) :
    ∃ y, Runs sc u points x y (pointsFee N) ∧ Untouched x y 10 48 ∧
      (∀i,i≠11 ∧ i≠37 ∧ i≠38 ∧ i≠41 ∧ i≠42 ∧ i≠43 ∧ i≠34 ∧ i≠32 ∧ i≠29 → y.index i=x.index i) ∧
      y.index 37=x.index 36+258*N ∧
      y.index 38=x.index 30+14*N ∧
      y.index 41=x.index 36+262*N ∧
      y.index 42=x.index 36+256*N ∧
      y.index 43=x.index 36+280*N ∧
      y.index 34=x.index 36+265*N ∧
      y.index 32=x.index 30+15*N ∧
      y.index 29=x.index 36+264*N := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 37 36 1 258 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 38 30 1 14 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 41 36 1 262 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 42 36 1 256 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y4,p4,e4⟩:=runUpRun sc u y3 43 36 1 280 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y5,p5,e5⟩:=runUpRun sc u y4 34 36 1 265 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y6,p6,e6⟩:=runUpRun sc u y5 32 30 1 15 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y7,p7,e7⟩:=runUpRun sc u y6 29 36 1 264 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [dim] at p0 e0
  rw [e0.kept 1 (by decide) (by decide),dim] at p1 e1
  rw [e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p2 e2
  rw [e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p3 e3
  rw [e3.kept 1 (by decide) (by decide),e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p4 e4
  rw [e4.kept 1 (by decide) (by decide),e3.kept 1 (by decide) (by decide),e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p5 e5
  rw [e5.kept 1 (by decide) (by decide),e4.kept 1 (by decide) (by decide),e3.kept 1 (by decide) (by decide),e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p6 e6
  rw [e6.kept 1 (by decide) (by decide),e5.kept 1 (by decide) (by decide),e4.kept 1 (by decide) (by decide),e3.kept 1 (by decide) (by decide),e2.kept 1 (by decide) (by decide),e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p7 e7
  have h:=(((((((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame).trans e4.toSame).trans e5.toSame).trans e6.toSame).trans e7.toSame)
  refine ⟨y7,(((((((p0.seq p1).seq p2).seq p3).seq p4).seq p5).seq p6).seq p7).mono (by unfold pointsFee;omega),
    ⟨fun _ l=>h.keep _ (by unfold guard;omega),h.field,h.val,h.res⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i l
    rw [e7.kept _ (by omega) (by omega),e6.kept _ (by omega) (by omega),e5.kept _ (by omega) (by omega),e4.kept _ (by omega) (by omega),e3.kept _ (by omega) (by omega),e2.kept _ (by omega) (by omega),e1.kept _ (by omega) (by omega),e0.kept _ (by omega) (by omega)]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,Nat.mul_comm N 258]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),Nat.mul_comm N 14]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 262]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 256]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.out,e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 280]
  · rw [e7.kept _ (by decide) (by decide),e6.kept _ (by decide) (by decide),e5.out,e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 265]
  · rw [e7.kept _ (by decide) (by decide),e6.out,e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 15]
  · rw [e7.out,e6.kept _ (by decide) (by decide),e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 264]

def arm : List Atom := [.mov 30 29,.mov 31 38,.mov 39 40]
def locate (t : Table) := (readCmd t ;;ₚ points) ;;ₚ block arm
def locateFee (N : Nat) := readFee N+pointsFee N+3

structure Prepared (x : Ctrl F P) (T N U V : Nat) : Prop where
  plan : Map x T N U (mirror V N) (x.index 40) 0
  tags : x.index 30=PortArm.Donor.bank T N
  left : x.index 31=mirror V N
  right : x.index 32=auxBase V N
  stop : x.index 34=PortArm.Donor.bank T N+N

theorem locateRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d)
    (p : Space R V T (physical u.n) d) :
    ∃y,Runs sc u (locate t) x y (locateFee (physical u.n)) ∧
      Untouched x y 10 48 ∧
      Prepared y (PortScanArena.mark u.n R) (physical u.n) (PortRole.bank u.n R) V := by
  obtain ⟨z,a,b,c⟩:=readRun sc sp ar dim reg p.nonzero
  obtain ⟨v,h,e,_,l,r,q,d₁,a₁,g,t₁,b₁⟩:=pointsRun sc u c.dim
  rw [c.base] at l q d₁ a₁ g b₁
  rw [c.mine] at r t₁
  let y:=after sc v arm
  have ca : Runs sc u (block arm) v y 3:=straight sc u v _
  have keep (i : Nat) (e : i≠30 ∧ i≠31 ∧ i≠39) : y.index i=v.index i := by
    simp [y,arm,after,act,setI,put,e.1,e.2.1,e.2.2]
  have same : Untouched x y 10 48:=
    ⟨fun i l=>(keep i (by omega)).trans ((e.same i l).trans (b.same i l)),
      e.field.trans b.field,e.val.trans b.val,e.res.trans b.res⟩
  have pos:=p.nonzero
  have big:=p.upper
  refine ⟨y,(a.seq h).seq ca,same,⟨⟨?_,?_,?_,?_,?_⟩,?_,(same.same _ (by decide)).trans dim,
    (keep _ (by decide)).trans d₁,(keep _ (by decide)).trans a₁⟩,?_,?_,?_,?_⟩
  · rw [keep _ (by decide),l];unfold offset PortScanArena.mark;omega
  · exact (keep _ (by decide)).trans r
  · simp [y,arm,after,act,setI,put]
  · simp
  · rw [keep _ (by decide),q];unfold offset PortScanArena.mark;omega
  · unfold offset PortScanArena.mark mirror;omega
  · simp [y,arm,after,act,setI,put,b₁]
    unfold PortArm.Donor.bank PortScanArena.mark;omega
  · simpa [y,arm,after,act,setI,put,mirror] using r
  · exact (keep _ (by decide)).trans t₁
  rw [keep _ (by decide),g]
  unfold PortArm.Donor.bank PortScanArena.mark;omega

#print axioms locateRun
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
