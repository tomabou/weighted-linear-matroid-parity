import PortChartGaugeFileRoutes
import PortSeatInstall
import PortSeatAssignment

/-! One-time launch only. Install the immutable cut/stripe table, initialize the empty file, and retain the full signed shadow if the boot phase provides it. This is not part of the iterative release or cap path. -/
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
def installBoot (t : Table) := PortSeat.installLocator t ;;ₚ blank t
def installFee (n : Nat) := 4120*(physical n*(physical n*width n))

structure BootFrame (x y : Ctrl F P) (n R : Nat) : Prop where
  ix : ∀i,spare R (vault n R) (physical n) i →
    i<table n R ∨ handle n R≤i → y.index i=x.index i
  field : y.field=x.field
  val : ∀i,i<vault n R ∨ vault n R+8*physical n≤i → y.value i=x.value i
  res : y.result=x.result

theorem BootFrame.low (q : BootFrame x y n R) (s : Space R (vault n R) T (physical n) d)
    (i : Nat) (e : i<10 ∨ 49≤i) (b : i<R+298*physical n) : y.index i=x.index i := by
  have :=s.upper
  exact q.ix _ (by unfold spare rootCell;omega) (by unfold table;omega)

theorem BootFrame.high (q : BootFrame x y n R) (s : Space R (vault n R) T (physical n) d)
    (i : Nat) (e : tail (vault n R) (physical n)≤i) : y.index i=x.index i := by
  have :=s.upper
  have :=s.nonzero
  have :=s.bounds
  unfold tail at e
  exact q.ix _ (by unfold spare rootCell tail;omega) (by unfold table handle;omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem installBootRun (sc : Scalars P) (a : Plan t u R x rr d₁) (q : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (sm : Bounded (physical u.n) ms) (none : v₀.cs=[]) :
    ∃ y,Runs sc u (installBoot t) x y (installFee u.n) ∧ BootFrame x y u.n R ∧
      Ready t u R y s rr v₀ d₁ ms (rank v₀) id ∧ Locator y u.n R := by
  have hn:=Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2
  have z:=space hn (Nat.zero_le (physical u.n)) R
  have p:=z.nonzero
  have h:=z.upper
  obtain ⟨v,b,f,e⟩:=PortSeat.installLocatorRun sc a.space a.arena a.size q.live.factors.inner
  have low (i : Nat) (l : i<10 ∨ 49≤i) (r : i<R+298*physical u.n) :
      v.index i=x.index i := f.same _ (by omega) (by unfold table;omega)
  have a₀ : Plan t u R v rr d₁ := by
    have hi:=ceiling t
    apply a.relocated
    · intro i k;exact low _ (by omega) (by omega)
    intro i k;unfold PortDeadlineMerge.key;rw [f.val];exact a.prices _ k
  have tags₀ : Tagged (PortScanArena.mark u.n R) (physical u.n) v ms := by
    intro i l
    exact (low _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)
      (by unfold PortArm.Donor.bank PortScanArena.mark;omega)).trans (tags i l)
  have q₀ : Live t u s v := by
    have g:=PortScanArena.below t u
    have hi:=ceiling t
    have near:=a.arena.above
    have r:=a.arena.safe
    have room : handle u.n R ≤ limit u.n R := by
      have w:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
        (FiveBound.width_pos hn))
      have y:=Nat.mul_le_mul_left (physical u.n) p
      rw [Nat.mul_comm (physical u.n) 64] at y
      unfold handle limit vault PortScanGrow.capacity PortScanGrow.factor
      rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,
        Nat.mul_left_comm (physical u.n) 1024]
      omega
    refine StencilPivotWindow.keep q ?_ (fun i _=>congrFun f.field i)
    intro i k
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at k
    change _ ∧ _ ∧ _ ∧ key t u.n≤PortFreshBank.top t u at g
    have bot : 49≤handle u.n R:=by unfold handle;omega
    exact f.same _ (by omega) (by unfold table;omega)
  obtain ⟨y,c,j,k⟩:=blankRun sc a₀ q₀ tags₀ sm none
  refine ⟨y,(b.seq c).mono ?_,⟨?_,j.field.trans f.field,?_,j.res.trans f.res⟩,k,j.locator z e⟩
  · have l:=(envelope hn).1
    unfold PortSeat.installFee installFee;omega
  · intro i l r
    exact (j.keep _ l).trans (f.same i (by have :=l.1;omega) r)
  intro i r;rw [j.val _ r,f.val]

theorem BootFrame.signed (q : BootFrame x y n R) (s : Space R (vault n R) T (physical n) d)
    (p : Signed n R x d₁ v₀) (bound : ∀i∈d₁.shelf.axes,i<physical n) :
    Signed n R y d₁ v₀ := by
  intro i m
  have l:=bound i m
  have hi:=s.upper
  have r:=p i m
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortShadow.base at r ⊢
  rw [q.val _ (by omega),q.val _ (by omega)]
  exact r

#print axioms installBootRun
#print axioms BootFrame.signed

end Repair

end Files
end Yard
end Trim
end PortGauge
