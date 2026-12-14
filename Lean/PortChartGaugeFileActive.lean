import PortChartGaugeFileOutput

/-! Linear re-arm of the actual cap bank after arbitrary changes of the clock or owner paint. No phase-length traversal is performed here. The live price addresses and historical names are preserved. -/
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

def rearm (t : Table) := (bankCmd t ;;ₚ stream) ;;ₚ update
def rearmFee (N : Nat) := 1700*N

theorem budget (pos : 64≤N) (short : d≤N) :
    bankFee N+(7*d+13)+(38*N+13)≤rearmFee N := by
  unfold bankFee readFee PortScanMeta.fee jumpFee rearmFee;omega

theorem Routed.registers (q : Routed x y (V+8*N) d) (h : Registers x N R V d)
    (pos : 64≤N) (hi : R+312*N≤V) : Registers y N R V d := by
  have k (i : Nat) (l : 83≤i) (r : i≤90) :=
    q.keep i (by unfold stable;omega) (by unfold flags;omega)
  exact ⟨(k _ (by decide) (by decide)).trans h.dst,(k _ (by decide) (by decide)).trans h.last,
    (k _ (by decide) (by decide)).trans h.null,(k _ (by decide) (by decide)).trans h.read,
    (k _ (by decide) (by decide)).trans h.write,(k _ (by decide) (by decide)).trans h.stop,
    (k _ (by decide) (by decide)).trans h.rst,(k _ (by decide) (by decide)).trans h.endAt,
    (q.keep _ (by unfold stable zeroCell;omega) (by unfold flags zeroCell;omega)).trans h.clear⟩

theorem Preserved.before (q : Preserved x y R V N d) (h : R+312*N≤V) (pos : 64≤N)
    (i : Nat) (low : i=1 ∨ 91≤i) (p : i<R+281*N) :
    y.index i=x.index i := by apply q.keep;unfold clearOf zeroCell flags;omega

theorem Preserved.words (q : Preserved x y R V (physical n) d) (s : Space R V T (physical n) d)
    (w : PortRole.Words n R x d₁) (bound : ∀i∈d₁.shelf.axes,i<physical n) :
    PortRole.Words n R y d₁ := by
  apply w.copy _ bound
  intro i l r
  have a:=s.nonzero
  unfold PortRole.bank at *
  exact q.before s.upper a _ (by omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem rearmRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (a : Authority x u.n R V v₀ d₁ ms f past)
    (reg : Registry x (physical u.n) R V v₀.cs.length)
    (w : PortRole.Words u.n R x d₁) (bound : ∀i∈d₁.shelf.axes,i<physical u.n) :
    ∃ y,Runs sc u (rearm t) x y (rearmFee (physical u.n)) ∧
      Preserved x y R V (physical u.n) v₀.cs.length ∧
      Stage y u.n R V v₀ d₁ ms f past ∧ Authority y u.n R V v₀ d₁ ms f past ∧
      Registry y (physical u.n) R V v₀.cs.length := by
  have l:=a.space.nonzero
  obtain ⟨v,b,e,m⟩:=bankRun sc sp ar dim reg l
  obtain ⟨z,c,g,p,h⟩:=streamRun sc u m l
  have q:=(Preserved.untouched e _ _ _ _).trans g
  obtain ⟨y,r,h₀,k⟩:=repairRun sc u (q.authority a) h
  have frame:=q.trans h₀.preserves
  have a' :=frame.authority a
  exact ⟨y,((b.seq c).seq r).mono (budget l a.short),frame,
    ⟨a'.toHome,a.space,frame.words a.space w bound,bound,
      h₀.registers p l a.space.upper,k⟩,a',reg.move frame a.space⟩

#print axioms rearmRun
#print axioms budget

end Repair

end Files
end Yard
end Trim
end PortGauge
