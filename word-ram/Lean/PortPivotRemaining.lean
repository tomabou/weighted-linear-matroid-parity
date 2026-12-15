import PortPivotBranch

/-! Remaining interface on even m≥4 only. The same fixed prefix, including both physical scans, handles odd and rank-two inputs outright. The conditional theorem is not a proof of LargeCore. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

open FiveMachine ParitySquare

structure Resume (sc : Scalars P) (u : Input F P) (z : Ctrl F P) : Prop where
  pc : z.pc=263
  large : 4 ≤ u.m
  mark : z.index 36=3
  start : Begin sc u {z with pc:=87}
  elapsed : best z < clock sc u z (record z)
  first : Augmented sc u z (record z)

theorem resume (s : Next sc u x) (large : 4 ≤ u.m) :
    Segment (machine tail sc u) x (idx x 263 36 3) 2 ∧ Resume sc u (idx x 263 36 3) := by
  obtain ⟨h1,h2⟩ := enter tail sc s
  rw [ite_eq_left (by omega)] at h2
  have k : Same {x with pc:=87} (idx x 263 36 3) := by
    have prior : Same {x with pc:=87} x := ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
    exact prior.index (by decide)
  have w := s.first
  exact ⟨.go h1 (.go h2 (.stay _)),rfl,large,rfl,k.restore s.start,s.elapsed,
    ⟨w.optimal.offer,w.optimal.least⟩,w.progress,w.earliest,w.feasible,w.balances,w.fewer,w.two⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem prefixCost (pos : 0 < u.m) (width : u.m ≤ u.n) {t : Nat}
    (h : t ≤ 154*u.m*u.n + (6*(u.m/2)+7*u.g+10) + (16*grand u+7)) :
    t+5 ≤ 220*u.m*u.n := by
  have n := Nat.lt_of_lt_of_le pos width
  have b : u.n ≤ u.m*u.n := by simpa using Nat.mul_le_mul_right u.n pos
  rw [Nat.mul_assoc] at h ⊢
  unfold Input.n at n width b ⊢
  unfold grand count Input.n at h
  omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem liveLarge (legal : u.Legal) (even : u.m%2=0) (large : 4 ≤ u.m) :
    ∃ z t, Segment (machine tail sc u) u.start z t ∧ t ≤ 220*u.m*u.n ∧ Resume sc u z := by
  obtain ⟨x,p,v,hx,hp⟩ := fullNext (branch tail) sc legal even
  obtain ⟨w,hz⟩ := resume tail sc hx large
  have := prefixCost legal.1 legal.2.1 hp
  exact ⟨_,_,join v w,by omega,hz⟩

theorem solvedTwo (k C : Nat) (legal : u.Legal) (rank : u.m=2) :
    Solved (program (body tail)) k (2*(C+220)) sc u := by
  obtain ⟨x,p,v,hx,hp⟩ := fullNext (branch tail) sc legal (by omega)
  obtain ⟨t,ht,w,right⟩ := rankTwoExit tail sc hx rank
  have walk := chain v w
  refine ⟨_,_,run_iff.mpr ⟨walk,Nat.le_refl _⟩,right,?_⟩
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  have h := prefixCost legal.1 legal.2.1 hp
  exact scale (by omega) (show (t+p)^(2*k) ≤ (220*u.m)^(2*k)*u.n^(5*k+2) from by
    calc
      _ ≤ (220*u.m*u.n)^(2*k) := Nat.pow_le_pow_left (by omega) _
      _ = _ := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))

theorem small [DecidableEq P] (k C : Nat) (legal : u.Legal) (simple : u.m%2=1 ∨ u.m=2) :
    Solved (program (body tail)) k (2*(C+220)) sc u := by
  rcases simple with odd|two
  · exact solvedOdd (body tail) sc u k (C+196) legal odd
  · exact solvedTwo tail sc k C legal two

theorem smallOn : On (fun m _ => m%2=1 ∨ m=2) := by
  intro k _
  refine ⟨program (body []),2*(0+220),by decide,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h s
  exact small [] sc k 0 h s

def LargeSpec (u : Input F P) (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Resume sc u x →
    ∃ t o, Walk (machine tail sc u) x t o ∧ u.right o ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem solvedLarge {k C : Nat} (legal : u.Legal) (even : u.m%2=0) (large : 4 ≤ u.m)
    (h : LargeSpec tail sc u k C) : Solved (program (body tail)) k (2*(C+220)) sc u := by
  obtain ⟨x,p,v,hp,hx⟩ := liveLarge tail sc legal even large
  obtain ⟨t,o,w,right,ht⟩ := h x hx
  have walk := chain v w
  exact ⟨_,_,run_iff.mpr ⟨walk,Nat.le_refl _⟩,right,
    chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def LargeCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → 4 ≤ u.m → LargeSpec tail sc u k C

theorem largeGoal (remaining : LargeCore) : Goal := by
  intro k hk
  obtain ⟨b,C,run⟩ := remaining k hk
  refine ⟨program (body b),2*(C+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal _
  by_cases easy : u.m%2=1 ∨ u.m=2
  · exact small b sc k C legal easy
  · have e : u.m%2=0 := by omega
    have m : 4 ≤ u.m := by have := legal.1;omega
    exact solvedLarge b sc legal e m (run F P sc u legal e m)

end PortPivot

