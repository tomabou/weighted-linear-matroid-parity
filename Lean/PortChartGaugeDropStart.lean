import PortChartGaugeDropShift

/-! Physical addresses for precisely the winning paid q-slot. Output location is the signed clock's existing pointer cell. -/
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

namespace Remove
variable {c r₁ e b' at₁ bound delta : Nat}
def locate := ((runUp 26 30 1 8 ;;ₚ runUp 28 36 1 297) ;;ₚ runUp 39 36 1 298)

def locateFee (N : Nat) := 612*N+9


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem locateRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N) :
    ∃ y, Runs sc u locate x y (locateFee N) ∧ Untouched x y 10 48 ∧
      (∀i,i≠11 ∧ i≠26 ∧ i≠28 ∧ i≠39 → y.index i=x.index i) ∧
      y.index 26=x.index 30+8*N ∧
      y.index 28=x.index 36+297*N ∧
      y.index 39=x.index 36+298*N := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 26 30 1 8 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 28 36 1 297 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 39 36 1 298 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [dim] at p0 e0
  rw [e0.kept 1 (by decide) (by decide),dim] at p1 e1
  rw [e1.kept 1 (by decide) (by decide),e0.kept 1 (by decide) (by decide),dim] at p2 e2
  have h:=((e0.toSame.trans e1.toSame).trans e2.toSame)
  refine ⟨y2,((p0.seq p1).seq p2).mono (by unfold locateFee;omega),
    ⟨fun _ l=>h.keep _ (by unfold guard;omega),h.field,h.val,h.res⟩,?_,?_,?_,?_⟩
  · intro i l
    rw [e2.kept _ (by omega) (by omega),e1.kept _ (by omega) (by omega),e0.kept _ (by omega) (by omega)]
  · rw [e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,Nat.mul_comm N 8]
  · rw [e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),Nat.mul_comm N 297]
  · rw [e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),Nat.mul_comm N 298]

def arm : List Atom := [.get 28 28,.inc 39,.lit 32 0,.lit 33 1]
def start (t : Table) := (readCmd t ;;ₚ locate) ;;ₚ block arm
def startFee (N : Nat) := readFee N+locateFee N+4

structure Cursor (y : Ctrl F P) (R N V d B : Nat) : Prop where
  first : y.index 26=V+8*N
  target : y.index 28=B
  zero : y.index 32=0
  one : y.index 33=1
  write : y.index 39=rootCell R N+1
  stop : y.index 40=V+8*N+4*d

theorem combined (g : Untouched x y 10 48) (h : Untouched y z 10 48) : Untouched x z 10 48 :=
  ⟨fun _ p=>(h.same _ p).trans (g.same _ p),h.field.trans g.field,h.val.trans g.val,h.res.trans g.res⟩

theorem startRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d)
    (pos : 64≤physical u.n) (point : x.index (zeroCell R (physical u.n))=B) :
    ∃ y,Runs sc u (start t) x y (startFee (physical u.n)) ∧ Untouched x y 10 48 ∧
      Cursor y R (physical u.n) V d B := by
  obtain ⟨v,b,g,l⟩:=readRun sc sp ar dim reg pos
  obtain ⟨z,c,h,e,a,t₁,q⟩:=locateRun sc u l.dim
  rw [l.base] at t₁ q
  rw [l.mine] at a
  let y:=after sc z arm
  have r : Runs sc u (block arm) z y 4:=straight sc u z _
  have j : Untouched z y 10 48:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i lo
    simp [y,after,arm,act,setI,put,show i≠28 by omega,show i≠39 by omega,
      show i≠32 by omega,show i≠33 by omega]
  have prev:=combined g h
  have value : z.index (R+297*physical u.n)=B:=
    (prev.same _ (by omega)).trans point
  refine ⟨y,(b.seq c).seq r,combined prev j,?_,?_,?_,?_,?_,?_⟩
  · simpa [y,after,arm,act,setI,put] using a
  · simp [y,after,arm,act,setI,put,t₁,value]
  · rfl
  · rfl
  · simp [y,after,arm,act,setI,put,q,rootCell]
  simpa [y,after,arm,act,setI,put] using (e _ (by decide)).trans l.stop

#print axioms startRun
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
