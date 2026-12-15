import PortScanCode

/-! First penalty and launch price pointers via literal increment loops. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


theorem penaltyStep (start : Begin sc u x) (h : Seek u x y j 90) (hj : j < u.g) :
    ∃ z, Segment (execute tail sc u) y z 5 ∧ Seek u x z (j+1) 90 ∧ z.index 14 = y.index 14 := by
  let a := jump y 91
  let b := idx a 92 12 (y.index 12 + 1)
  let c := idx b 93 12 (y.index 12 + 2)
  let d := idx c 94 13 (y.index 13 + 1)
  let e := jump d 90
  have lim : y.index 1 = u.g := (h.same.idx _ (by decide)).trans start.mem.frame.width
  have h₁ : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=3) h.pc]
    change Op.step (if y.index 1 ≤ y.index 13 then jump y 95 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr hj),h.pc]
  have h₂ : execute tail sc u a = .step b := by rw [fetch tail sc (n:=4) (y:=a) rfl]; rfl
  have h₃ : execute tail sc u b = .step c := by rw [fetch tail sc (n:=5) (y:=b) rfl]; rfl
  have h₄ : execute tail sc u c = .step d := by rw [fetch tail sc (n:=6) (y:=c) rfl]; rfl
  have h₅ : execute tail sc u d = .step e := by rw [fetch tail sc (n:=7) (y:=d) rfl]; rfl
  have s₁ : Same x b := (h.same.moved (pc:=91)).index (by decide)
  have s₂ : Same x c := s₁.index (by decide)
  have s₃ : Same x d := s₂.index (by decide)
  refine ⟨e,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.stay _))))),⟨rfl,s₃.moved,h.row,?_,?_⟩,rfl⟩
  · change y.index 12 + 2 = slot (j+1)
    rw [h.main]; unfold slot; omega
  · change y.index 13 + 1 = j+1
    rw [h.num]

theorem penaltyLoop (start : Begin sc u x) (h : Seek u x y j 90) (t : Nat) (lim : j+t = u.g) :
    ∃ z, Segment (execute tail sc u) y z (5*t) ∧ Seek u x z (u.g) 90 ∧ z.index 14 = y.index 14 := by
  induction t generalizing y j with
  | zero =>
    have hj : j=u.g := by omega
    subst j
    exact ⟨_,.stay _,h,rfl⟩
  | succ t ih =>
    obtain ⟨w,v,hw,eq⟩ := penaltyStep tail sc start h (by omega)
    obtain ⟨z,q,hz,eq'⟩ := ih hw (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join v q,hz,eq'.trans eq⟩

theorem penaltyExit (start : Begin sc u x) (h : Seek u x y (u.g) 90) :
    execute tail sc u y = .step (jump y 95) := by
  have lim : y.index 1 = u.g := (h.same.idx _ (by decide)).trans start.mem.frame.width
  rw [fetch tail sc (n:=3) h.pc]
  change Op.step (if y.index 1 ≤ y.index 13 then jump y 95 else jump y (y.pc+1)) = _
  rw [lim,h.num,ite_eq_left (Nat.le_refl _)]

theorem launchStep (start : Begin sc u x) (h : Seek u x y j 96) (hj : j < count u) :
    ∃ z, Segment (execute tail sc u) y z 5 ∧ Seek u x z (j+1) 96 ∧ z.index 14 = y.index 14 := by
  let a := jump y 97
  let b := idx a 98 12 (y.index 12 + 1)
  let c := idx b 99 12 (y.index 12 + 2)
  let d := idx c 100 13 (y.index 13 + 1)
  let e := jump d 96
  have lim : y.index 4 = count u := (h.same.idx _ (by decide)).trans start.mem.frame.count
  have h₁ : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=9) h.pc]
    change Op.step (if y.index 4 ≤ y.index 13 then jump y 101 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr hj),h.pc]
  have h₂ : execute tail sc u a = .step b := by rw [fetch tail sc (n:=10) (y:=a) rfl]; rfl
  have h₃ : execute tail sc u b = .step c := by rw [fetch tail sc (n:=11) (y:=b) rfl]; rfl
  have h₄ : execute tail sc u c = .step d := by rw [fetch tail sc (n:=12) (y:=c) rfl]; rfl
  have h₅ : execute tail sc u d = .step e := by rw [fetch tail sc (n:=13) (y:=d) rfl]; rfl
  have s₁ : Same x b := (h.same.moved (pc:=97)).index (by decide)
  have s₂ : Same x c := s₁.index (by decide)
  have s₃ : Same x d := s₂.index (by decide)
  refine ⟨e,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.stay _))))),⟨rfl,s₃.moved,h.row,?_,?_⟩,rfl⟩
  · change y.index 12 + 2 = slot (j+1)
    rw [h.main]; unfold slot; omega
  · change y.index 13 + 1 = j+1
    rw [h.num]

theorem launchLoop (start : Begin sc u x) (h : Seek u x y j 96) (t : Nat) (lim : j+t = count u) :
    ∃ z, Segment (execute tail sc u) y z (5*t) ∧ Seek u x z (count u) 96 ∧ z.index 14 = y.index 14 := by
  induction t generalizing y j with
  | zero =>
    have hj : j=count u := by omega
    subst j
    exact ⟨_,.stay _,h,rfl⟩
  | succ t ih =>
    obtain ⟨w,v,hw,eq⟩ := launchStep tail sc start h (by omega)
    obtain ⟨z,q,hz,eq'⟩ := ih hw (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join v q,hz,eq'.trans eq⟩

theorem launchExit (start : Begin sc u x) (h : Seek u x y (count u) 96) :
    execute tail sc u y = .step (jump y 101) := by
  have lim : y.index 4 = count u := (h.same.idx _ (by decide)).trans start.mem.frame.count
  rw [fetch tail sc (n:=9) h.pc]
  change Op.step (if y.index 4 ≤ y.index 13 then jump y 101 else jump y (y.pc+1)) = _
  rw [lim,h.num,ite_eq_left (Nat.le_refl _)]

theorem keepPenalty (start : Begin sc u x) (h : Seek u x y u.g 90) :
    ∃ z, Segment (execute tail sc u) y z 2 ∧ Seek u x z u.g 96 ∧ z.index 14 = slot u.g := by
  let a := jump y 95
  let b := idx a 96 14 (y.index 12)
  have h1 := penaltyExit tail sc start h
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=8) (y:=a) rfl]; rfl
  exact ⟨b,.go h1 (.go h2 (.stay _)),⟨rfl,(h.same.moved (pc:=95)).index (by decide),h.row,
    h.main,h.num⟩,h.main⟩

theorem readSeed (start : Begin sc u x) (pos : 0 < u.m) (even : u.m%2=0)
    (h : Seek u x y (count u) 96) (pen : y.index 14 = slot u.g) :
    ∃ z, Segment (execute tail sc u) y z 6 ∧ ScanRow u x z 0 := by
  let a := jump y 101
  let b := idx a 102 15 (y.index 12+1)
  let c := idx b 103 16 (y.index 14+1)
  let d := val c 104 9 (y.value (y.index 14) - y.value (y.index 12))
  let e := val d 105 10 (d.value (y.index 14+1) - d.value (y.index 12+1))
  let f := idx e 106 17 0
  have h1 := launchExit tail sc start h
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=14) (y:=a) rfl]; rfl
  have h3 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=15) (y:=b) rfl]; rfl
  have h4 : execute tail sc u c = .step d := by rw [fetch tail sc (n:=16) (y:=c) rfl]; rfl
  have h5 : execute tail sc u d = .step e := by rw [fetch tail sc (n:=17) (y:=d) rfl]; rfl
  have h6 : execute tail sc u e = .step f := by rw [fetch tail sc (n:=18) (y:=e) rfl]; rfl
  have sb : Same x b := (h.same.moved (pc:=101)).index (by decide)
  have sc' : Same x c := sb.index (by decide)
  have sd : Same x d := sc'.value (by decide) (by decide)
  have se : Same x e := sd.value (by decide) (by decide)
  refine ⟨f,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),⟨rfl,se.index (by decide),h.row,h.main,?_⟩,?_,?_⟩
  · change y.index 12 + 1 = slot (count u + 0) + 1
    exact congrArg (fun n=>n+1) h.main
  · change 0 = 0 * span u + 0
    simp
  · have eq : best f = gap u x 0 u.g := by
      change Lex.mk (y.value (y.index 14) - y.value (y.index 12))
        (d.value (y.index 14+1) - d.value (y.index 12+1)) = _
      rw [pen,h.main,h.same.val _ (by unfold slot;omega),h.same.val _ (by unfold slot;omega),
        sd.val _ (by unfold slot;omega),sd.val _ (by unfold slot;omega)]
      rfl
    rw [eq]
    exact seed start pos even

theorem startScan (start : Begin sc u x) (pos : 0 < u.m) (even : u.m%2=0) :
    ∃ z, Segment (execute tail sc u) x z (5*count u+11) ∧ ScanRow u x z 0 := by
  obtain ⟨a,s₁,ha⟩ := initCount tail sc start
  obtain ⟨b,s₂,hb,_⟩ := penaltyLoop tail sc start ha u.g (by omega)
  obtain ⟨c,s₃,hc,eq⟩ := keepPenalty tail sc start hb
  obtain ⟨d,s₄,hd,eq'⟩ := launchLoop tail sc start hc (u.m/2) rfl
  obtain ⟨e,s₅,he⟩ := readSeed tail sc start pos even hd (eq'.trans eq)
  rw [show 5*count u+11 = 6 + 5*(u.m/2) + 2 + 5*u.g + 3 by unfold count;omega]
  exact ⟨e,join s₁ (join s₂ (join s₃ (join s₄ s₅))),he⟩

#print axioms startScan
end PortEvent
