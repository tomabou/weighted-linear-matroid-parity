import PortEpochDoorAfter
import PortOwnerFloor
/-! One two-pass temporary index. Relay each physical slot's immutable
numeric identity word to its disclosure cell (and back to i+1). -/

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

def lane (T i : Nat) := slot T i+1
def muxBody := block [.save 25 26,.inc 25,.inc 25,.inc 26,.inc 27]
def loopMux := loop (.le 1 27) muxBody
def mux := block [.mov 25 42,.inc 25,.lit 27 0] ;;ₚ loopMux

structure Wires (T N : Nat) (x y : Ctrl F P) : Prop where
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  fix : ∀j,j<25∨27<j → (∀i,i<N→j≠lane T i) → y.index j=x.index j

theorem Wires.stable (w:Wires T N x y) (i:Nat) (e:i<25∨27<i)
    (d:i<T∨T+2*N≤i) : y.index i=x.index i :=
  w.fix i e (fun _ _=>by unfold lane slot;omega)

theorem Wires.chain (a : Wires T N x y) (b : Wires T N y z) : Wires T N x z :=
  ⟨b.field.trans a.field,b.val.trans a.val,b.res.trans a.res,
    fun _ e h=>(b.fix _ e h).trans (a.fix _ e h)⟩

def Pins (T N C : Nat) (x:Ctrl F P) := ∀i,i<N→x.index (lane T i)=C+i

theorem bodyRun (sc:Scalars P) (u:Input F P) (p:128≤T) (atT:x.index 25=lane T k)
    (atC:x.index 26=C+k) (pos:x.index 27=k) (here:k<N) :
    ∃y, Runs sc u muxBody x y 5 ∧ Wires T N x y ∧ y.index 25=lane T (k+1) ∧
      y.index 26=C+(k+1) ∧ y.index 27=k+1 ∧ y.index (lane T k)=C+k ∧
      ∀i,i≠k→y.index (lane T i)=x.index (lane T i) := by
  let v:=setI x (lane T k) (C+k)
  let y:=after sc v [.inc 25,.inc 25,.inc 26,.inc 27]
  have enter:act sc x (.save 25 26)=v:=by rw [act,atT,atC]
  have rb:Runs sc u muxBody x y 5:=by
    have r:=straight sc u x [.save 25 26,.inc 25,.inc 25,.inc 26,.inc 27]
    rw [after,enter] at r
    exact r
  have m:128≤lane T k:=by unfold lane slot;omega
  have ir (j : Nat) (s:j<25∨27<j) : y.index j=v.index j:=by
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨_,rb,⟨rfl,rfl,rfl,fun j h e=>(ir j h).trans (set_ne _ _ (e k here))⟩,?_,?_,?_,
    (ir _ (by omega)).trans (set_eq _ _ _),?_⟩
  · change v.index 25+1+1=_
    rw [show v.index 25=x.index 25 by unfold v;rw [set_ne _ _ (by omega)],atT]
    unfold lane slot;omega
  · change v.index 26+1=_
    rw [show v.index 26=x.index 26 by unfold v;rw [set_ne _ _ (by omega)],atC];omega
  · change v.index 27+1=_
    rw [show v.index 27=x.index 27 by unfold v;rw [set_ne _ _ (by omega)],pos]
  intro i e
  exact (ir _ (by unfold lane slot;omega)).trans (set_ne _ _ (by unfold lane slot;omega))

theorem muxLoopRun (sc:Scalars P) (u:Input F P) (p:128≤T) (n:Nat)
    (count:k+n=N) (size:x.index 1=N) (atT:x.index 25=lane T k)
    (atC:x.index 26=C+k) (pos:x.index 27=k) :
    ∃y, Runs sc u loopMux x y (7*n+1) ∧ Wires T N x y ∧
      ∀i,i<N→y.index (lane T i)=if k≤i then C+i else x.index (lane T i) := by
  induction n generalizing k x with
  | zero =>
    have halt:test x (.le 1 27):=by rw [test,size,pos];omega
    exact ⟨_,Runs.stop _ _ halt _,⟨rfl,rfl,rfl,fun _ _ _=>rfl⟩,fun i h=>by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    have go:¬test x (.le 1 27):=by rw [test,size,pos];omega
    obtain ⟨v,b,e,f,g,h,j,a⟩:=bodyRun sc u p atT atC pos (show k<N by omega)
    obtain ⟨y,z,m,fix⟩:=ih (k:=k+1) (by omega)
      ((e.stable _ (by decide) (by omega)).trans size) f g h
    refine ⟨_,(Runs.again go b z).mono (by omega),e.chain m,?_⟩
    intro i hi
    rw [fix _ hi]
    by_cases d:i=k
    · subst i;rw [ite_eq_right (by omega),ite_eq_left (by omega),j]
    rw [a _ d];split <;> split <;> first | rfl | omega

theorem muxRun (sc:Scalars P) (u:Input F P) (p:128≤T) (size:x.index 1=N)
    (atT:x.index 42=T) (atC:x.index 26=C) :
    ∃y, Runs sc u mux x y (7*N+4) ∧ Wires T N x y ∧ Pins T N C y := by
  let v:=after sc x [.mov 25 42,.inc 25,.lit 27 0]
  have w:Wires T N x v:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i e _
    simp only [v,after,act]
    repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,r,f,h⟩:=muxLoopRun sc u p N (k:=0) (by omega)
    ((w.stable _ (by decide) (by omega)).trans size)
    (by change x.index 42+1=lane T 0;rw [atT];rfl) (C:=C) atC rfl
  refine ⟨_,((straight sc u x [.mov 25 42,.inc 25,.lit 27 0]).seq r).mono
    (by simp;omega),w.chain f,fun i l=>?_⟩
  rw [h _ l,ite_eq_left (by omega)]

#print axioms muxRun
end Bit
end PortEpoch.Physical.Reader
