import PortChartSignedPreload

/-! Persistent state through signed priority preparation. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

open PortSignedCap (contactTime beforeContact)
open PortShadow (Signed Moved)
open PortChart.Exit (Network Ports)
variable {δ : Lex P}

open PortSeat (handle depot table Hooks Locator Locked)
open PortChart.Exit.Reopen (bud)
variable {routes : Nat→List Nat}


theorem Loaded.low (p : Loaded t u R x y s rr v₀ d₁ ms f past) (i : Nat)
    (l : header t≤i) (h : i<R+296*physical u.n) : y.index i=x.index i := by
  obtain ⟨z,e,m⟩:=p.trace
  have hi:=p.ready.bank.space.upper
  have wide:=p.wide
  exact (m.keep _ (by omega) (.inl h)).trans
    (e.keep _ (by unfold clearOf flags zeroCell;omega))

theorem Loaded.steady (p : Loaded t u R x y s rr v₀ d₁ ms f past) (i : Nat)
    (h : vault u.n R+12*physical u.n≤i) : y.index i=x.index i ∧ y.value i=x.value i := by
  obtain ⟨z,e,m⟩:=p.trace
  have hi:=p.ready.bank.space.upper
  have n:=p.ready.bank.space.nonzero
  have sh:=p.ready.bank.space.length
  refine ⟨(m.keep _ (by omega) (by omega)).trans
    (e.keep _ (by unfold clearOf flags zeroCell;omega)),
    (m.vals _ (by omega)).trans (congrFun e.val i)⟩

theorem Loaded.signed (p : Loaded t u R x y s rr v₀ d₁ ms f past)
    (h : Signed u.n R x d₁ v₀) : Signed u.n R y d₁ v₀ := by
  obtain ⟨z,e,m⟩:=p.trace
  have n:=p.ready.bank.space.nonzero
  intro i mi
  unfold PortDeadlineMerge.key
  rw [m.vals _ (by unfold PortLaunch.Records.ptr PortShadow.base;omega),m.vals _ (by unfold PortLaunch.Records.ptr PortShadow.base;omega),e.val]
  exact h _ mi

theorem Loaded.saved (p : Loaded t u R x y s rr v₀ d₁ ms f past) (h : PortFreshBank.Stored t u x xs) :
    PortFreshBank.Stored t u y xs := by
  have g:=PortFreshBank.before t u
  have hi:=p.ready.plan.arena.above
  exact h.keep fun i l r=>p.low _ (by omega) (by omega)

theorem Loaded.strips (p : Loaded t u R x y s rr v₀ d₁ ms f past) (h : PortStrips.Board t u R d₁ x) :
    PortStrips.Board t u R d₁ y := by
  have g:=PortFreshBank.before t u
  have hi:=p.ready.plan.arena.above
  unfold PortFreshBank.top at hi
  have keep : PortStrips.Preserved u.n R x y:=by
    intro i l r
    unfold PortStrips.base at l
    unfold PortStrips.output at r
    exact p.low _ (by omega) (by omega)
  have e:=h.copy keep
  exact ⟨e.pos,e.B,e.D,e.N,e.E,e.rows,e.cols⟩

theorem Loaded.banks (p : Loaded t u R x y s rr v₀ d₁ ms f past) (h : Banks t u d₀ S₀ x) :
    Banks t u d₀ S₀ y := by
  have g:=PortFreshBank.before t u
  have hi:=p.ready.plan.arena.above
  unfold PortFreshBank.top PortFreshBank.base extent positions queueBase PortChart.flags at hi
  refine ⟨h.tracked.move ?_ ?_,h.manifest.move ?_,?_⟩
  · intro i hi
    apply p.low <;>unfold PortChart.flags <;>omega
  · intro i hi
    apply p.low <;>unfold positions queueBase PortChart.flags <;>omega
  · intro i l r
    unfold PortChart.flags at r
    exact p.low _ (by omega) (by omega)
  rw [p.low _ (by omega) (by omega)]
  exact h.room

theorem Loaded.locator (p : Loaded t u R x y s rr v₀ d₁ ms f past) (h : Locator x u.n R) : Locator y u.n R :=
  h.transport fun i l _=>(p.steady i l).1

theorem Loaded.locked (p : Loaded t u R x y s rr v₀ d₁ ms f past) (h : Locked x u.n R v₀ routes)
    (bounds : ∀k∈v₀.cs,bud v₀ k<physical u.n) :
    Locked y u.n R v₀ routes := by
  have n:=p.ready.bank.space.nonzero
  have a:=Nat.mul_le_mul_left (physical u.n) n
  rw [Nat.mul_comm (physical u.n) 64] at a
  have b:=h.transfer (y:=y) bounds
    (fun i l _=>(p.steady i (by unfold handle at l;omega)).1)
    (fun i l _=>(p.steady i (by unfold depot at l;omega)).1)
  exact ⟨b.content,b.holds⟩


#print axioms Loaded.low
#print axioms Loaded.steady
#print axioms Loaded.signed
#print axioms Loaded.saved
#print axioms Loaded.strips
#print axioms Loaded.banks
#print axioms Loaded.locator
#print axioms Loaded.locked
end Repair
end Files
end Yard
end Trim
end PortGauge
