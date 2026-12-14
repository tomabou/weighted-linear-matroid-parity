import PortEpochTint
/-! Simultaneous linear mask scan. Two indirect loads, short-circuit
checks and cursor increments. No arbitrary shift/add per inner probe. -/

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

def raise := block [.lit 19 1]
def check := fork (.le 20 10) skip (fork (.le 21 10) skip raise)
def readBits : List Atom := [.get 20 16,.get 21 18,.inc 16,.inc 18]
def stage := block readBits ;;ₚ check
def detect := loop (.le 48 16) stage

theorem checkRun (sc : Scalars P) (u : Input F P) (zero : x.index 10=0) :
    ∃ y, Runs sc u check x y 5 ∧ Quiet x y 19 20 ∧
    (y.index 19≠0 ↔ x.index 19≠0 ∨ x.index 20≠0 ∧ x.index 21≠0) := by
  by_cases i : x.index 20=0
  · have a : test x (.le 20 10):=by rw [test,zero,i];omega
    exact ⟨_,(Runs.yes a (Runs.skip _ _ _) _).mono (by decide),Quiet.refl _ _ _,by simp [i]⟩
  have a : ¬test x (.le 20 10):=by rw [test,zero];omega
  by_cases j : x.index 21=0
  · have b : test x (.le 21 10):=by rw [test,zero,j];omega
    exact ⟨_,(Runs.no a (Runs.yes b (Runs.skip _ _ _) _) _).mono (by decide),
      Quiet.refl _ _ _,by simp [j]⟩
  have b : ¬test x (.le 21 10):=by rw [test,zero];omega
  refine ⟨_,Runs.no a (Runs.no b (straight sc u x [.lit 19 1]) _) _,
    ⟨rfl,rfl,rfl,fun _ _=>set_ne _ _ (by omega)⟩,?_⟩
  change (1:Nat)≠0 ↔ _
  simp [i,j]

theorem stageRun (sc : Scalars P) (u : Input F P) (zero : x.index 10=0)
    (hi : 128≤x.index 18) :
    ∃ y, Runs sc u stage x y 9 ∧ Quiet x y 16 22 ∧
      y.index 16=x.index 16+1 ∧ y.index 18=x.index 18+1 ∧
      (y.index 19≠0 ↔ x.index 19≠0 ∨ x.index (x.index 16)≠0 ∧ x.index (x.index 18)≠0) := by
  let w:=after sc x readBits
  have e : w.index 21=x.index (x.index 18):=by
    change (setI x 20 (x.index (x.index 16))).index (x.index 18)=_
    exact set_ne _ _ (by omega)
  obtain ⟨y,r,b,g⟩:=checkRun (x:=w) sc u zero
  rw [e] at g
  refine ⟨_,(straight sc u x readBits).seq r,⟨b.vals,b.field,b.res,?_⟩,
    b.same _ (by decide),b.same _ (by decide),g⟩
  intro j h
  rw [b.same _ (by omega)]
  simp only [w,after,readBits,act]
  repeat rw [set_ne _ _ (by omega)]

def Present (x : Ctrl F P) (n : Nat) := ∃ i,i<n ∧
    x.index (x.index 16+i)≠0 ∧ x.index (x.index 18+i)≠0

theorem trail (a : Quiet x y 16 22) (l : 128≤x.index 16) (r : 128≤x.index 18)
    (left : y.index 16=x.index 16+1) (right : y.index 18=x.index 18+1) :
    Present x (n+1) ↔ (x.index (x.index 16)≠0 ∧ x.index (x.index 18)≠0) ∨ Present y n := by
  have read (i : Nat) :
      y.index (y.index 16+i)=x.index (x.index 16+(i+1)) ∧
      y.index (y.index 18+i)=x.index (x.index 18+(i+1)) := by
    rw [left,right,a.same _ (by omega),a.same (x.index 18+1+i) (by omega),
      show x.index 16+1+i=x.index 16+(i+1) by omega,
      show x.index 18+1+i=x.index 18+(i+1) by omega]
    exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨i,m,h,k⟩
    cases i with
    | zero => exact .inl ⟨h,k⟩
    | succ i =>
      exact .inr ⟨i,by omega,by rw [(read i).1];exact h,by rw [(read i).2];exact k⟩
  rintro (⟨h,k⟩|⟨i,n,h,k⟩)
  · exact ⟨0,by omega,h,k⟩
  exact ⟨i+1,by omega,by rw [←(read i).1];exact h,by rw [←(read i).2];exact k⟩

theorem detectRun (sc : Scalars P) (u : Input F P) (zero : x.index 10=0)
    (l : 128≤x.index 16) (r : 128≤x.index 18) (stop : x.index 48=x.index 16+n) :
    ∃ y, Runs sc u detect x y (11*n+1) ∧ Quiet x y 16 22 ∧
    (y.index 19≠0 ↔ x.index 19≠0 ∨ Present x n) := by
  induction n generalizing x with
  | zero =>
    have on : test x (.le 48 16):=by rw [test,stop];omega
    exact ⟨_,Runs.stop _ _ on _,Quiet.refl _ _ _,by simp [Present]⟩
  | succ n ih =>
    have on : ¬test x (.le 48 16):=by rw [test,stop];omega
    obtain ⟨z,s,a,p,q,h⟩:=stageRun sc u zero r
    obtain ⟨y,t,b,k⟩:=ih ((a.same 10 (by decide)).trans zero) (by omega) (by omega)
      (by rw [a.same _ (by decide),stop,p];omega)
    refine ⟨_,(Runs.again on s t).mono (by omega),a.trans b,?_⟩
    rw [k,h,trail a l r p q,_root_.or_assoc]

#print axioms detectRun

end PortEpoch.Physical.Reader

