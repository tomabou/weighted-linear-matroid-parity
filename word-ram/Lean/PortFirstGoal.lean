import PortScanRow
import PortDualEvent

/-! The PC142 interface. Every result through the first positive dual event is obtained from a finite uniform prefix. The conditional goal below isolates the remaining search, not an unproved startup assumption. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


theorem finish (start : Begin sc u x) (h : ScanRow u x y u.m) :
    execute tail sc u y = .step (jump y 142) := by
  have lim : y.index 0 = u.m := (h.track.same.idx _ (by decide)).trans start.mem.frame.height
  rw [fetch tail sc (n:=19) h.track.pc]
  change Op.step (if y.index 0 ≤ y.index 11 then jump y 142 else jump y (y.pc+1)) = _
  rw [lim,h.track.row,ite_eq_left (Nat.le_refl _)]

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem duration (legal : u.Legal) (even : u.m%2=0) {t : Nat} (ht : t ≤ u.m*spanTime u) :
    t+1+(5*count u+11) ≤ 35*u.m*u.n := by
  have hm := legal.1
  have hn := legal.2.1
  have size := bounds even
  have rows : spanTime u ≤ 29*u.n := by unfold spanTime; omega
  have run := Nat.le_trans ht (Nat.mul_le_mul_left u.m rows)
  have prefix' : 5*count u+12 ≤ 6*(2*u.n) := by omega
  have cost : 5*count u+12 ≤ 6*(u.m*u.n) :=
    Nat.le_trans prefix' (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right u.n (by omega)))
  rw [← Nat.mul_assoc, Nat.mul_comm u.m, Nat.mul_assoc] at run
  rw [Nat.mul_assoc]
  omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Ready (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop where
  pc : x.pc = 142
  beginState : Begin sc u {x with pc:=87}
  event : Dual u x

theorem firstScan (start : Begin sc u x) (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (execute tail sc u) x z t ∧ t ≤ 35*u.m*u.n ∧ Ready sc u z ∧ Same x z := by
  obtain ⟨a,p,ha⟩ := startScan tail sc start legal.1 even
  obtain ⟨b,t,q,ht,hb⟩ := scanRows tail sc start even ha u.m (Nat.zero_add _)
  have r : Segment (execute tail sc u) b (jump b 142) 1 :=
    .go (finish tail sc start hb) (.stay _)
  let z := jump b 142
  have same : Same x z := hb.track.same.moved
  have restored := same.restore start
  have e₁ := event start even hb.opt
  have e₂ : First u z (best z) := by
    have matchTable : table u z = table u x := by simp only [table,same.field]
    rw [First,same.endpoints,matchTable]
    exact e₁
  have d' := dual (x:={z with pc:=87}) restored even e₂
  have d : Dual u z := ⟨d'.first,d'.timed,d'.initial,d'.closed,d'.current,d'.openNow⟩
  refine ⟨z,_,join p (join q r),?_,⟨rfl,restored,d⟩,same⟩
  rw [Nat.add_comm 1 t]
  exact duration legal even ht

theorem fullFirst (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (execute tail sc u) u.start z t ∧ Ready sc u z ∧
      t ≤ 67*u.m*u.n + (6*(u.m/2)+7*u.g+10) + (16*grand u+7) := by
  obtain ⟨x,s,p,hs,hx⟩ := fullStartup (scanCode tail) sc u legal even
  obtain ⟨z,t,q,ht,hz,_⟩ := firstScan tail sc hx legal even
  refine ⟨_,_,join p q,hz,?_⟩
  rw [Nat.mul_assoc] at ht hs ⊢
  omega

def FirstSpec (u : Input F P) (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Ready sc u x →
    ∃ t y, Segment (execute tail sc u) x y t ∧ End sc u y ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem searchOfFirst {k C : Nat} (legal : u.Legal) (even : u.m%2=0)
    (engine : FirstSpec tail sc u k C) :
    SearchSpec (scanCode tail) sc u k (2*(C+35)) := by
  intro x hx
  obtain ⟨a,p,v,hp,ha,_⟩ := firstScan tail sc hx legal even
  obtain ⟨t,y,w,hy,ht⟩ := engine a ha
  exact ⟨_,_,join v w,hy,
    chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def FirstCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → FirstSpec tail sc u k C

theorem coreOfFirst (engine : FirstCore) : SearchCore := by
  intro k hk
  obtain ⟨b,C,run⟩ := engine k hk
  refine ⟨scanCode b,2*(C+35),?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact searchOfFirst b sc h e (run F P sc u h e)

theorem firstGoal (engine : FirstCore) : FiveMachine.Goal :=
  searchGoal (coreOfFirst engine)

#print axioms firstScan
#print axioms fullFirst
#print axioms firstGoal
end PortEvent
