import PortChartGaugeRiseMotion

/-! Search a stable q-slot in the live descriptor array. This is a bounded linear instruction scan and reads no semantic key oracle. -/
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

def skip := Replay.many 26 4
def hit := block [.lit 32 1]
def same := fork (.le 31 28) (fork (.le 28 31) hit skip) skip
def turn := block [.get 31 26] ;;ₚ same
def seek := loop (.le 33 32) turn
def occurs (x : Ctrl F P) (D d B : Nat) : Prop :=
  x.index (D+4*d)=B ∧ ∀i,i<d→x.index (D+4*i)≠B

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem sameRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u same x (if x.index 31=x.index 28 then setI x 32 1
      else setI x 26 (x.index 26+4)) 7 := by
  by_cases a : x.index 31≤x.index 28
  · by_cases b : x.index 28≤x.index 31
    · rw [ite_eq_left (by omega)]
      exact Runs.yes (d:=.le 31 28) a ((Runs.yes (d:=.le 28 31) b (straight sc u x [.lit 32 1]) _).mono (by decide)) _
    rw [ite_eq_right (by omega)]
    exact Runs.yes (d:=.le 31 28) a (Runs.no (d:=.le 28 31) b (Replay.manyRun sc u x 26 4) _) _
  rw [ite_eq_right (by omega)]
  exact (Runs.no (d:=.le 31 28) a (Replay.manyRun sc u x 26 4) _).mono (by decide)

theorem seekRun (sc : Scalars P) (u : Input F P) (p : occurs x D d B)
    (start : x.index 26=D) (low : 49≤D) (target : x.index 28=B)
    (ready : x.index 32=0) (one : x.index 33=1) :
    ∃ y,Runs sc u seek x y (10*d+11) ∧ Untouched x y 26 32 ∧
      y.index 26=D+4*d := by
  induction d generalizing x D with
  | zero=>
    have no : ¬test x (.le 33 32):=by rw [test,one,ready];decide
    let a:=setI x 31 (x.index (x.index 26))
    let z:=setI a 32 1
    have found:=p.1
    simp only [Nat.mul_zero,Nat.add_zero] at found
    have eq : a.index 31=a.index 28:=by
      unfold a;rw [set_eq,set_ne _ _ (by decide),start,found,target]
    have move:=sameRun sc u a
    rw [ite_eq_left eq] at move
    have endAt : test z (.le 33 32):=by
      unfold z a;rw [test,set_eq,set_ne _ _ (by decide),set_ne _ _ (by decide),one];decide
    have m : Runs sc u (block [.get 31 26]) x a 1:=straight sc u x _
    refine ⟨z,Runs.again no (m.seq move) (Runs.stop sc u endAt _),
      ⟨?_,rfl,rfl,rfl⟩,?_⟩
    · intro i h;unfold z a;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    unfold z a;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),start];rfl
  | succ d ih=>
    have no : ¬test x (.le 33 32):=by rw [test,one,ready];decide
    let a:=setI x 31 (x.index (x.index 26))
    let z:=setI a 26 (a.index 26+4)
    have miss : a.index 31≠a.index 28:=by
      unfold a;rw [set_eq,set_ne _ _ (by decide),start,target]
      exact p.2 0 (by omega)
    have move:=sameRun sc u a
    rw [ite_eq_right miss] at move
    have m : Runs sc u (block [.get 31 26]) x a 1:=straight sc u x _
    have eq (i : Nat) (h : i≠26) (s : i≠31) : z.index i=x.index i:=by
      unfold z a;rw [set_ne _ _ h,set_ne _ _ s]
    have tail : occurs z (D+4) d B:=by
      constructor
      · rw [eq _ (by omega) (by omega),show D+4+4*d=D+4*(d+1) by omega]
        exact p.1
      intro i e
      rw [eq _ (by omega) (by omega),show D+4+4*i=D+4*(i+1) by omega]
      exact p.2 _ (by omega)
    obtain ⟨y,r,f,l⟩:=ih tail
      (by unfold z a;rw [set_eq,set_ne _ _ (by decide),start])
      (by omega) ((eq _ (by decide) (by decide)).trans target)
      ((eq _ (by decide) (by decide)).trans ready) ((eq _ (by decide) (by decide)).trans one)
    refine ⟨y,(Runs.again no (m.seq move) r).mono (by omega),⟨?_,f.field,f.val,f.res⟩,by omega⟩
    intro i h
    exact (f.same _ h).trans (eq _ (by omega) (by omega))

#print axioms seekRun
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
