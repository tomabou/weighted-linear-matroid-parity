import PortDiscovery

/-! The interpreter now reaches a decoded ordinary discovery, with either a closed post-discovery frame or a same-root collision. The rest of the uniform search remains a separate obligation. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Keep.bestEq (h : Keep x y) : best y = best x := by
  rw [best,best,h.main,h.aux]

omit [DecidableEq F] [Field F] [LE P] [DecidableLE P] in
theorem Keep.atBest (h : Keep x y) (w : AtBest u x i j) : AtBest u y i j := by
  refine ⟨w.1,w.2.1,?_⟩
  rw [h.bestEq,w.2.2,gap,gap,h.same.price,h.same.price]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] [LT P] [Std.LawfulOrderLT P] in
theorem Keep.ready (h : Keep x y) (start : Ready sc u x) (even : u.m%2=0) :
    Ready sc u {y with pc:=142} := by
  have s : Same {x with pc:=87} y := ⟨h.same.idx,h.same.val,h.same.field,h.same.res⟩
  have old := s.restore start.beginState
  have eq : table u y = table u x := by simp only [table,h.same.field]
  have e : First u y (best y) := by
    rw [h.bestEq,First,h.same.endpoints,eq]
    exact start.event.first
  have d := dual old even e
  exact ⟨rfl,old,d.first,d.timed,d.initial,d.closed,d.current,d.openNow⟩

structure Found (sc : Scalars P) (u : Input F P) (y : Ctrl F P) : Prop where
  pc : y.pc=192
  input : Ready sc u {y with pc:=142}
  found : ∃ i j, y.index 11 = count u+i ∧ y.index 13=j ∧ AtBest u y i j ∧ DecodedGate u y i j

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem locateTime (pos : 0 < u.m) (legal : u.m ≤ u.n) (even : u.m%2=0)
    (w : AtBest u x i j) {t : Nat} (ht : t ≤ 6) :
    t+(i*seekRowTime u+5*j+5)+(6*(count u+i)+5*j+8) ≤ 28*u.m*u.n := by
  have size := bounds even
  have hi := w.1
  have hj := w.2.1
  have bound : seekRowTime u ≤ 12*u.n := by
    unfold seekRowTime Input.n; unfold Input.n at legal; omega
  have row := Nat.mul_le_mul (Nat.le_of_lt hi) bound
  rw [←Nat.mul_assoc,Nat.mul_comm u.m,Nat.mul_assoc] at row
  have mn := Nat.mul_le_mul_right u.n (show 2 ≤ u.m by omega)
  rw [Nat.mul_assoc]
  omega

theorem locateGate (start : Ready sc u x) (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (locate tail sc u) x z t ∧ t ≤ 28*u.m*u.n ∧ Found sc u z ∧ Keep x z := by
  obtain ⟨i,j,w,h⟩ := bestExists start even
  obtain ⟨a,p,ha,pa⟩ := keyScan tail sc start w
  obtain ⟨b,q,hb,pb,cur⟩ := readCursor tail sc start ha pa
  obtain ⟨z,t,v,ht,hz⟩ := flags tail sc hb pb cur h
  have k := hz.keys.keep
  have beginZ := k.ready sc start even
  have w' := k.atBest w
  have f : Flags u z z i j := by
    simp only [Flags,Firing,k.same.field]; exact hz.flags
  have d := decoded beginZ even w' f
  exact ⟨_,_,join p (join q v),locateTime legal.1 legal.2.1 even w ht,
    ⟨hz.pc,beginZ,i,j,hz.keys.row,hz.keys.col,w',d⟩,k⟩

theorem fullGate (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (locate tail sc u) u.start z t ∧ Found sc u z ∧
      t ≤ 95*u.m*u.n + (6*(u.m/2)+7*u.g+10) + (16*grand u+7) := by
  obtain ⟨x,s,p,hx,hs⟩ := fullFirst (findCode tail) sc legal even
  obtain ⟨z,t,q,ht,hz,_⟩ := locateGate tail sc hx legal even
  refine ⟨_,_,join p q,hz,?_⟩
  rw [Nat.mul_assoc] at ht hs ⊢
  omega

def GateSpec (u : Input F P) (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Found sc u x →
    ∃ t y, Segment (locate tail sc u) x y t ∧ End sc u y ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem firstOfGate {k C : Nat} (legal : u.Legal) (even : u.m%2=0)
    (engine : GateSpec tail sc u k C) :
    FirstSpec (findCode tail) sc u k (2*(C+28)) := by
  intro x hx
  obtain ⟨a,p,v,hp,ha,_⟩ := locateGate tail sc hx legal even
  obtain ⟨t,y,w,hy,ht⟩ := engine a ha
  exact ⟨_,_,join v w,hy,
    chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def GateCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → GateSpec tail sc u k C

theorem coreOfGate (engine : GateCore) : FirstCore := by
  intro k hk
  obtain ⟨b,C,run⟩ := engine k hk
  refine ⟨findCode b,2*(C+28),?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact firstOfGate b sc h e (run F P sc u h e)

theorem gateGoal (engine : GateCore) : FiveMachine.Goal :=
  firstGoal (coreOfGate engine)

#print axioms locateGate
#print axioms fullGate
#print axioms gateGoal
end PortEvent
