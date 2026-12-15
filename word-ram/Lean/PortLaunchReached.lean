import PortLaunchDebit

/-! No host assumption, no assumed reachable configuration, no
generic signed-price module. The same fixed finite instruction body
executes the first weighted exchange and the next receipt from PC 0. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortPrefix PortBill PortDispatchSteps
open RollKernel (Recipe)
open PortChart.PriceBank (program)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {c : Nat}

theorem reached (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest back : Program) (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m) :
    ∃ (D : Job F P) (z : Ctrl F P) (i : Nat), D.u=u ∧ D.sc=sc ∧
      Segment (PortController.step
        (body a program reject ret (lead a.tab program ++ rest) back) sc u) u.start z i ∧
      i ≤ preambleCost 4 u.m u.n + 640*u.n ∧ Opened a.tab program D z ∧
      Certified u.m u.n (nextLog a.tab D z) ∧
      Extends (initialLog D) (nextLog a.tab D z) ∧ size (initialLog D) < size (nextLog a.tab D z) := by
  obtain ⟨suffix,p⟩ := placed a program reject ret (lead a.tab program ++ rest) back
  obtain ⟨_,h,x,j,r,lim,pc,b⟩ :=
    fullStart a.tab program 4 suffix sc legal even large PriceBank.uniform
  rw [←p] at r
  let D := fromResume a.tab h legal even
  have q : Started a.tab program D x := started pc b
  obtain ⟨z,l,t,bound,out,done⟩ := recovered a reject ret rest back q
  have f := opened out done
  change l ≤ 640*u.n at bound
  exact ⟨D,z,_,rfl,rfl,PortController.join r t,by omega,f,f.log⟩

theorem fromStart (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest back : Program) (cap : 64 ≤ c) (deg : Nat)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m) :
    ∃ (D : Job F P) (x : Ctrl F P) (i : Nat), D.u=u ∧ D.sc=sc ∧
      Segment (PortController.step
        (body a program reject ret (lead a.tab program ++ rest) back) sc u) u.start x i ∧
      i ≤ preambleCost 4 u.m u.n ∧ Started a.tab program D x ∧
      Certified u.m u.n (initialLog D) ∧ ∃ v,
        Certified u.m u.n v ∧ Extends (initialLog D) v ∧ size (initialLog D) < size v ∧
        Transition a ret (front a program reject (lead a.tab program ++ rest)) back sc u c deg
          (initialLog D) v (diff (spent u.n v) (spent u.n (initialLog D))) x
          (Received a.tab program D v) := by
  obtain ⟨suffix,p⟩ := placed a program reject ret (lead a.tab program ++ rest) back
  obtain ⟨_,h,x,j,r,lim,pc,b⟩ :=
    fullStart a.tab program 4 suffix sc legal even large PriceBank.uniform
  rw [←p] at r
  let D := fromResume a.tab h legal even
  have q : Started a.tab program D x := started pc b
  exact ⟨D,x,j,rfl,rfl,r,lim,q,beginPhase a reject ret rest back cap deg q⟩

#print axioms reached
#print axioms fromStart

end PortLaunch
