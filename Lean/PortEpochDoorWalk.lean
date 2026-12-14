import PortEpochDoorBlot
import PortEpochDoorVisible
/-! Uniform traversal over the current gate registry, charging exactly
one full membership scan per direct child rather than per live key. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}

variable {ask:Nat→Bool}
def Tagged (x:Ctrl F P) (p n N : Nat) (w:Books P) (ask:Nat→Bool) (ks:List Nat) :=
  ∀i (lt:i<ks.length),Tag x p n N w ask ks[i] (x.index 35+4*i)

def debit (N : Nat) (ks : List Nat) (ask : Nat→Bool) :=
  26*ks.length + (ks.filter ask).length*(19*N+23)+1

theorem walkRun (sc:Scalars P) (u:Input F P) (d:Bitmap x n p L)
    (c:Tagged x p n N w ask ks)
    (stop:x.index 46=x.index 35+4*ks.length) :
    ∃y,Runs sc u traverse x y (debit N ks ask) ∧ Spread x y p n N ∧
      ∀i,i<N→(y.index (p+i)≠0↔x.index (p+i)≠0 ∨ chosen w ask L ks i) := by
  induction ks generalizing x with
  | nil =>
    have low:test x (.le 46 35):=by rw [test,stop,List.length_nil];omega
    exact ⟨_,(Runs.stop sc u low _).mono (by simp [debit]),
      ⟨rfl,rfl,rfl,fun _ _ _=>rfl⟩,fun _ _=>by simp [chosen]⟩
  | cons j ks ih =>
    have l:=d.low
    rw [List.length_cons] at stop
    have run:¬test x (.le 46 35):=by rw [test,stop];omega
    have head:Tag x p n N w ask j (x.index 35):=c 0 (by simp)
    obtain ⟨z,r,e,next,vals⟩:=pushRun sc u d head
    have tail:Tagged z p n N w ask ks:=by
      intro i hi
      have b:=c (i+1) (by rw [List.length_cons];omega)
      rw [List.getElem_cons_succ,show x.index 35+4*(i+1)=z.index 35+4*i by omega] at b
      exact b.copy (fun j h=>e.keep j (by omega) (.inr h))
    obtain ⟨y,s,g,q⟩:=ih (e.hold d) tail (by rw [e.keep 46 (by decide) (by omega)];omega)
    refine ⟨_,(Runs.again run r s).mono ?_,e.trans g,?_⟩
    · unfold debit
      rw [List.filter_cons,List.length_cons]
      by_cases b : ask j=true
      · rw [ite_eq_left b,ite_eq_left b,List.length_cons,Nat.add_mul,Nat.one_mul];omega
      rw [ite_eq_right b,ite_eq_right b];omega
    intro i mi
    rw [q _ mi,vals _ mi,chosen.more,_root_.or_assoc]

#print axioms walkRun
end Bit
end PortEpoch.Physical.Reader
