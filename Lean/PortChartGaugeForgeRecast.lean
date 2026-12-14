import PortChartGaugeForgeAddress

/-! Assembly of the linear mirror copy, reversible conversion, and exact preservation frame. Capsule reset is not required after a split. -/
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

structure Preserves (x y : Ctrl F P) (V N : Nat) : Prop where
  same : ∀i,i<10 ∨ 49≤i→i<mirror V N ∨ V+16*N≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Preserves.safe (e : Preserves x y V N) (R : Nat) (p : 64≤N) :
    Safe x y R V N := by
  have b:=Nat.mul_le_mul_left N p
  rw [Nat.mul_comm N 64] at b
  refine ⟨?_,e.field,fun i _=>congrFun e.val i,e.res⟩
  intro i l;exact e.same _ l.1 (by unfold spare tail at l;unfold mirror;omega)

theorem Preserves.register (e : Preserves x y V N) (s : Space R V T N d)
    (r : Registry x N R V d) : Registry y N R V d := by
  have p:=s.nonzero
  have h:=s.upper
  exact ⟨(e.same _ (by unfold rootCell;omega) (by unfold rootCell mirror;omega)).trans r.base,
     (e.same _ (by unfold rootCell;omega) (by unfold rootCell mirror;omega)).trans r.endAt⟩

theorem Preserves.home (e : Preserves x y V (physical n)) (s : Space R V T (physical n) d)
    (r : Home x n R V v₀ f past) : Home y n R V v₀ f past := by
  have p:=s.nonzero
  have h:=s.upper
  apply Rise.transfer r
  · exact fun i l k=>e.same _ (by omega) (by unfold mirror;omega)
  · exact fun j _ i _=>e.same _ (by unfold masks;omega) (by unfold masks;omega)
  exact fun _ _ _=>congrFun e.val _

def convert := all ;;ₚ middle
def cmd (t : Table) := locate t ;;ₚ convert

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem convertRun (sc : Scalars P) (u : Input F P)
    (h : Donors T N U func ms) (g : Slots T N x func)
    (t₀ : Tagged T N x ms) (m : Prepared x T N U V)
    (hi : T+9*N≤V) :
    ∃ y,Runs sc u convert x y (42*N+19) ∧
      Preserves x y V N ∧ Mirror y N U V ms := by
  have lo:=h.low
  obtain ⟨z,b,a⟩:=copyAll sc u m.tags m.left m.right m.stop
    (by unfold PortArm.Donor.bank;omega) (by unfold PortArm.Donor.bank mirror;omega)
    (by unfold mirror auxBase;omega)
  have kept (i : Nat) (l : cold i) (r : i<mirror V N) :=
    a.keep i l (.inl r) (by unfold mirror at r;unfold auxBase;omega)
  have slots : Slots T N z func:=
    ⟨g.bounded,fun j p=>(kept _ (by unfold cold slot;omega)
      (by unfold slot mirror;omega)).trans (g.addr j p),
      fun j p=>(kept _ (by unfold cold slot;omega)
      (by unfold slot mirror;omega)).trans (g.name j p)⟩
  have map : Map z T N U (mirror V N) (x.index 40) 0:=
    ⟨m.plan.range.move (fun _ a b=>kept _ (by unfold cold;omega) (by unfold mirror;omega)),
     m.plan.room,(kept _ (by unfold cold;decide) (by unfold mirror;omega)).trans m.plan.dim,
     (kept _ (by unfold cold;decide) (by unfold mirror;omega)).trans m.plan.first,
     (kept _ (by unfold cold;decide) (by unfold mirror;omega)).trans m.plan.role⟩
  have data (j : Nat) (l : j<N) : z.index (mirror V N+j)=encode (ms j):=by
    rw [a.data _ l,raw,t₀ _ l]
  obtain ⟨y,q,r⟩:=middleRun sc u h slots map data
  refine ⟨y,(b.seq q).mono (by omega),⟨?_,r.field.trans a.field,r.val.trans a.val,
    r.res.trans a.res⟩,r.roles,?_⟩
  · intro i l w
    have sep : i<mirror V N ∨ mirror V N+N≤i:=by unfold mirror at *;omega
    exact (r.keep i (by unfold stable;omega) sep).trans
      (a.keep i (by unfold cold;omega) sep (by unfold mirror at w;unfold auxBase;omega))
  intro i l
  exact (r.keep _ (by unfold stable auxBase;omega) (by unfold auxBase mirror;omega)).trans
    (a.addr i l)

#print axioms convertRun
#print axioms Preserves.home
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
