import PortChartGaugeFileFetch

/-! Fixed setup of the compact-to-reusable file traversal, with independent source key and mask bases. -/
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

def setupCmd := ((((runUp 25 31 1 16 ;;ₚ runUp 26 31 1 8) ;;ₚ runUp 27 36 1 280) ;;ₚ runUp 29 36 1 256) ;;ₚ runUp 32 33 1 1) ;;ₚ block [.mov 10 34,.mov 22 32,.mov 23 31,.lit 28 0]
def setupFee (N : Nat) := 576*N+19
def startCmd (t : Table) := fetch t ;;ₚ setupCmd
def startFee (n : Nat) := fetchFee n+setupFee (physical n)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem setupRun (sc : Scalars P) (u : Input F P) (p : Fingers x N R V J E X) :
    ∃y,Runs sc u setupCmd x y (setupFee N) ∧ Untouched x y 10 48 ∧
      Control y N J (X+N) E V (V+16*N) (V+8*N) (R+256*N) (R+280*N) := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 25 31 1 16 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 26 31 1 8 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 27 36 1 280 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 29 36 1 256 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y4,p4,e4⟩:=runUpRun sc u y3 32 33 1 1 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [e0.keep 1 (by unfold guard;omega)] at p1 e1
  rw [e1.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e0.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e2.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e1.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e0.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e3.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e2.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e1.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e0.keep 1 (by unfold guard;omega)] at p4 e4

  let y:=after sc y4 [.mov 10 34,.mov 22 32,.mov 23 31,.lit 28 0]
  have endRun : Runs sc u (block [.mov 10 34,.mov 22 32,.mov 23 31,.lit 28 0]) y4 y 4:=
    straight sc u y4 _
  have f:=((((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame).trans e4.toSame)
  have keep (i : Nat) (e : i<10 ∨ 48<i) : y.index i=x.index i := by
    simp only [y,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact f.keep _ (by unfold guard;omega)
  refine ⟨y,(((((p0.seq p1).seq p2).seq p3).seq p4).seq endRun).mono ?_,⟨keep,f.field,f.val,f.res⟩,
    ⟨(keep _ (by decide)).trans p.dim,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩⟩
  · unfold setupFee
    rw [p.dim]
    omega
  · change y4.index 34=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.card]
  · change y4.index 32=_
    rw [e4.out,e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.axes,p.dim,Nat.mul_comm N 1];omega
  · change y4.index 31=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.vault]
  · change y4.index 24=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.stop]
  · change y4.index 25=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,p.vault,p.dim,Nat.mul_comm N 16]
  · change y4.index 26=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),p.vault,p.dim,Nat.mul_comm N 8]
  · change y4.index 27=_
    rw [e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.base,p.dim,Nat.mul_comm N 280]
  · change y4.index 29=_
    rw [e4.kept _ (by decide) (by decide),e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),p.base,p.dim,Nat.mul_comm N 256]

theorem startRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (ctrl : Words x (control t u.n) p₀) :
    ∃y,Runs sc u (startCmd t) x y (startFee u.n) ∧ Untouched x y 10 48 ∧
      Control y (physical u.n) p₀.B (p₀.X+physical u.n) p₀.E (vault u.n R)
        (vault u.n R+16*physical u.n) (vault u.n R+8*physical u.n) (PortScanArena.mark u.n R) (PortRole.bank u.n R) := by
  obtain ⟨v,b,g,p⟩:=fetchRun sc sp a dim inner ctrl
  obtain ⟨y,c,e,h⟩:=setupRun sc u p
  exact ⟨y,b.seq c,⟨fun i a=>(e.same _ a).trans (g.same _ a),e.field.trans g.field,
    e.val.trans g.val,e.res.trans g.res⟩,h⟩

#print axioms startRun

end Files
end Yard
end Trim
end PortGauge
