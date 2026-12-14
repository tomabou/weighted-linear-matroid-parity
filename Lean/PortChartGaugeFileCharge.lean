import PortChartGaugeFileReady

/-! The charged epoch and linear re-arm programs, including signed refresh Plan, live matrix and metadata after code execution. The qslot relation remains stable within an epoch. -/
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

theorem envelope (pos : 0<n) :
    blankFee n≤2800*(physical n*(physical n*width n)) ∧
    renewFee n≤2800*(physical n*(physical n*width n)) := by
  have p : 64≤physical n:=by unfold physical;omega
  have g:=Nat.mul_le_mul_left (physical n) p
  rw [Nat.mul_comm (physical n) 64] at g
  have h:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n)
    (FiveBound.width_pos pos))
  unfold blankFee renewFee Files.fee startFee fetchFee emptyFee Reroll.seekFee setupFee
    loopFee commitFee primeFee vaultFee warmFee
  rw [Nat.mul_add (physical n) (4*_),
    Nat.mul_left_comm (physical n) 4,Nat.mul_comm (physical n) 14,
    Nat.mul_add (physical n) (24*_),Nat.mul_left_comm (physical n) 24,
    Nat.mul_comm (physical n) 76,Nat.mul_comm (physical n) 47,Nat.mul_comm (physical n) 11]
  omega

theorem Preserved.after (q : Preserved x y R V N d) (s : Space R V T N d)
    (i : Nat) (l : V+12*N≤i) : y.index i=x.index i := by
  have :=s.nonzero
  have :=s.upper
  exact q.stage s _ (by omega) (by unfold zeroCell;omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] in
theorem Preserved.live (q : Preserved x y R (vault u.n R) (physical u.n) d)
    (s₀ : Space R (vault u.n R) (roof u.n R) (physical u.n) d)
    (ar : Arena t u R x) (b : Live t u s x) (wide : 128≤header t) : Live t u s y := by
  have p:=s₀.nonzero
  have hi:=ar.safe
  have m:=ar.above
  have g:=PortScanArena.below t u
  have gap : vault u.n R+12*physical u.n ≤ limit u.n R := by
    have h:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
      (FiveBound.width_pos (n:=u.n) (by unfold physical at p;omega)))
    have e:=Nat.mul_le_mul_left (physical u.n) p
    rw [Nat.mul_comm (physical u.n) 64] at e
    unfold limit PortScanGrow.capacity PortScanGrow.factor vault
    rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,
      Nat.mul_left_comm (physical u.n) 1024]
    omega
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun q.field i)
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  change _ ∧ _ ∧ _ ∧ key t u.n≤PortFreshBank.top t u at g
  by_cases k : x.index (header t+1)≤i
  · exact q.after s₀ _ (by omega)
  have hl:=s₀.upper
  exact q.keep _ (by unfold clearOf zeroCell flags;omega)

theorem Ready.rearm (a : Ready t u R x s rr v₀ d₁ ms f past)
    (sc : Scalars P) (wide : 128≤header t) :
    ∃ y,Runs sc u (rearm t) x y (rearmFee (physical u.n)) ∧
      Preserved x y R (vault u.n R) (physical u.n) v₀.cs.length ∧
      Stage y u.n R (vault u.n R) v₀ d₁ ms f past ∧ Ready t u R y s rr v₀ d₁ ms f past := by
  obtain ⟨y,b,g,h,v,e⟩:=rearmRun sc a.plan.space a.plan.arena a.plan.size a.bank a.reg
    a.plan.words a.plan.bound
  have upper:=a.bank.space.upper
  have lo:=a.bank.space.nonzero
  have p : Plan t u R y rr d₁ := by
    apply a.plan.relocated
    · intro i c;exact g.before upper lo _ (by omega) (by omega)
    intro i c
    have d:=a.plan.prices i c
    unfold PortDeadlineMerge.key
    rw [g.val];exact d
  have tag : Tagged (PortScanArena.mark u.n R) (physical u.n) y ms := by
    intro i l
    exact (g.before upper lo _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)
      (by unfold PortArm.Donor.bank PortScanArena.mark;omega)).trans (a.tags i l)
  exact ⟨y,b,g,h,p,g.live h.space a.plan.arena a.live wide,tag,e,v⟩

#print axioms Ready.rearm
#print axioms envelope

end Repair

end Files
end Yard
end Trim
end PortGauge
