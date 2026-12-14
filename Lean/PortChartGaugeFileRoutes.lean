import PortChartGaugeFileCharge
import PortSeatInstall
import PortSeatAssignment

/-! The epoch pass and clock re-arm preserve all live route pointers, the reserved lookup table and immutable route bits. Heights and the signed shadow are distinct on hidden axes. -/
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
variable {rr : PortRoster.Roster}

open PortSeat (Locator Locked Hooks table handle depot)
open PortChart.Exit.Reopen (bud)
open PortShadow (Signed)
variable {routes : Nat→List Nat}

set_option linter.unusedSectionVars false

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem Safe.locator (q : Safe x y R (vault n R) (physical n))
    (s : Space R (vault n R) T (physical n) d) (p : Locator x n R) : Locator y n R :=
  p.transport (fun _ l h=>q.auxiliary s _ l (by unfold handle at h;omega))

theorem Safe.hooks (q : Safe x y R (vault n R) (physical n))
    (s : Space R (vault n R) T (physical n) d) (p : Hooks x n R v₀ routes)
    (b : ∀ k∈v₀.cs,bud v₀ k<physical n) : Hooks y n R v₀ routes :=
  p.move b (fun _ l h=>q.auxiliary s _ (by unfold handle at l;omega)
    (by unfold handle at h;omega)) (fun _ l _=>q.high s _ l)

theorem Safe.locked (q : Safe x y R (vault n R) (physical n))
    (s : Space R (vault n R) T (physical n) d) (p : Locked x n R v₀ routes)
    (b : ∀ k∈v₀.cs,bud v₀ k<physical n) : Locked y n R v₀ routes :=
  p.transfer b (fun _ l h=>q.auxiliary s _ (by unfold handle at l;omega)
    (by unfold handle at h;omega)) (fun _ l _=>q.high s _ l)

theorem Preserved.locator (q : Preserved x y R (vault n R) (physical n) d)
    (s : Space R (vault n R) T (physical n) d) (p : Locator x n R) : Locator y n R :=
  p.transport (fun _ l _=>q.after s _ l)

theorem Preserved.locked (q : Preserved x y R (vault n R) (physical n) d)
    (s : Space R (vault n R) T (physical n) d) (p : Locked x n R v₀ routes)
    (b : ∀ k∈v₀.cs,bud v₀ k<physical n) : Locked y n R v₀ routes := by
  have m:=s.bounds
  exact p.transfer b (fun _ l _=>q.after s _ (by unfold handle at l;omega))
    (fun _ l _=>q.after s _ (by unfold depot at l;omega))

theorem Preserved.hooks (q : Preserved x y R (vault n R) (physical n) d)
    (s : Space R (vault n R) T (physical n) d) (p : Hooks x n R v₀ routes)
    (b : ∀ k∈v₀.cs,bud v₀ k<physical n) : Hooks y n R v₀ routes := by
  have m:=s.bounds
  exact p.move b (fun _ l _=>q.after s _ (by unfold handle at l;omega))
    (fun _ l _=>q.after s _ (by unfold depot at l;omega))

theorem Safe.signed (q : Safe x y R V (physical n))
    (s : Space R V T (physical n) d)
    (p : Signed n R x d₁ v₀) (bound : ∀i∈d₁.shelf.axes,i<physical n) :
    Signed n R y d₁ v₀ := by
  intro i m
  have l:=bound i m
  have hi:=s.upper
  have r:=p i m
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortShadow.base at r ⊢
  rw [q.val _ (by omega),q.val _ (by omega)]
  exact r

theorem Preserved.signed (q : Preserved x y R V (physical n) d)
    (p : Signed n R x d₁ v₀) : Signed n R y d₁ v₀ := by
  intro i m
  unfold PortDeadlineMerge.key
  rw [q.val]
  exact p i m


omit [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem Ready.jump (a : Ready t u R x s rr v₀ d₁ ms f past) (pc : Nat) :
    Ready t u R (ParityRectRun.jump x pc) s rr v₀ d₁ ms f past := by
  have g : Preserved x (ParityRectRun.jump x pc) R (vault u.n R) (physical u.n) v₀.cs.length :=
    ⟨fun _ _=>rfl,rfl,rfl,rfl⟩
  have k : Safe x (ParityRectRun.jump x pc) R (vault u.n R) (physical u.n) :=
    ⟨fun _ _=>rfl,rfl,fun _ _=>rfl,rfl⟩
  exact ⟨k.plan a.bank.space a.plan,a.live,a.tags,a.reg.move g a.bank.space,g.authority a.bank⟩

#print axioms Ready.jump
#print axioms Safe.locator
#print axioms Safe.signed
#print axioms Safe.hooks
#print axioms Preserved.locked

end Repair

end Files
end Yard
end Trim
end PortGauge
