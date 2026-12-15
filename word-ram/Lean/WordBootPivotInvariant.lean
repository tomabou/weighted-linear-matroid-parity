import WordBootPivotBlock
import PortPivotGoal
import Mathlib.Tactic.IntervalCases

/-! A control-flow check for the real first-pivot suffix. In particular
its only old price reads address two valid ordinary line primary prices. -/
namespace WordBootPivotInvariant
open Lean.Grind ParityCode ParityMachine ParityRectRun WordRAM
open ParityPriceDigits (count)
open PortController (slot)

def Safe (u : Input F P) (x : Ctrl F P) : Prop :=
  let p := x.pc
  let j := x.index 25
  let best := x.index 30
  let c := count u
  (192≤p ∧ p≤257) ∧ x.index 4=c ∧
  (198≤p → j≤c) ∧
  (204≤p ∧ p≤243 → j<c) ∧
  (201≤p ∧ p≤243 ∨ 250≤p → x.index 28=slot j) ∧
  (244≤p ∧ p≤248 → x.index 28+2=slot j) ∧
  (p=249 → x.index 28+1=slot j) ∧
  (203≤p → best≤c) ∧
  (203≤p ∧ (p<240 ∨ 242<p) ∧ best<c → x.index 33=slot best) ∧
  (229≤p ∧ p≤238 → best<c) ∧
  (240≤p ∧ p≤242 → best=j) ∧
  (198≤p ∧ p≤202 → j=0)

theorem start {u : Input F P} {x : Ctrl F P} (pc : x.pc=192)
    (c : x.index 4=count u) : Safe u x := by
  unfold Safe
  simp [pc,c]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x y : Ctrl F P}

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem step (h : Safe u x) (before : x.pc<257)
    (e : PortPivot.live [] sc u x = .step y) : Safe u y ∧ y.value=x.value := by
  have hn : x.pc-192<65 := by have hp := h.1; omega
  have low : 192≤x.pc := h.1.1
  let k := x.pc-192
  have ke : x.pc=192+k := by omega
  have kl : k<65 := hn
  rw [PortPivot.pc [] sc ke] at e
  unfold Safe at h ⊢
  simp only [ke] at h
  clear before hn low
  clear_value k
  interval_cases k
  · change ParityCode.decode sc u x (.inc (.reg 20) (.reg 6)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 21) (.reg 20)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 22) (.reg 21)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 23) (.reg 22)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 24) (.reg 23)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.lit (.reg 25) 0) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.lit (.reg 26) 0) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.lit (.reg 27) 1) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.lit (.reg 28) 16) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.lit (.reg 29) 0) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 30) (.reg 4)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 4) (.reg 25) 251) = .step y at e
    by_cases test : x.index 4≤x.index 25 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 1) (.reg 25) 223) = .step y at e
    by_cases test : x.index 1≤x.index 25 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 34) (.reg 0)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 34) (.reg 2) 243) = .step y at e
    by_cases test : x.index 34≤x.index 2 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.dec (.reg 34) (.reg 34)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.entry (.ptr 6) (.reg 34) (.reg 26)) = .step y at e
    by_cases test : x.index 34<u.m ∧ x.index 26<u.n <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.entry (.ptr 20) (.reg 34) (.reg 27)) = .step y at e
    by_cases test : x.index 34<u.m ∧ x.index 27<u.n <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.iszero (.ptr 6) 212) = .step y at e
    by_cases test : x.field (x.index 6)=0 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 213) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.iszero (.ptr 20) 206) = .step y at e
    by_cases test : x.field (x.index 20)=0 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 35) (.reg 34)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 35) (.reg 2) 243) = .step y at e
    by_cases test : x.index 35≤x.index 2 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.dec (.reg 35) (.reg 35)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.entry (.ptr 21) (.reg 35) (.reg 26)) = .step y at e
    by_cases test : x.index 35<u.m ∧ x.index 26<u.n <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.entry (.ptr 22) (.reg 35) (.reg 27)) = .step y at e
    by_cases test : x.index 35<u.m ∧ x.index 27<u.n <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.prod (.ptr 23) (.ptr 6) (.ptr 22)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.prod (.ptr 24) (.ptr 20) (.ptr 21)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 23) (.ptr 23) (.ptr 24)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.iszero (.ptr 23) 214) = .step y at e
    by_cases test : x.field (x.index 23)=0 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 228) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 35) (.reg 29)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 34) (.reg 29)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 29) (.reg 29)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 29) (.reg 29)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 228) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 4) (.reg 30) 239) = .step y at e
    by_cases test : x.index 4≤x.index 30 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.leW (.ptr 28) (.ptr 33) 231) = .step y at e
    by_cases test : x.value (x.index 28)≤x.value (x.index 33) <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 243) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.leW (.ptr 33) (.ptr 28) 233) = .step y at e
    by_cases test : x.value (x.index 33)≤x.value (x.index 28) <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 239) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 34) (.reg 31) 235) = .step y at e
    by_cases test : x.index 34≤x.index 31 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 239) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 31) (.reg 34) 237) = .step y at e
    by_cases test : x.index 31≤x.index 34 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 243) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.le (.reg 35) (.reg 32) 243) = .step y at e
    by_cases test : x.index 35≤x.index 32 <;> simp only [ParityCode.decode,Adr.atReg,test,ite_true,ite_false,ite_eq_left,ite_eq_right] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 239) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 30) (.reg 25)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 31) (.reg 34)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 32) (.reg 35)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.mov (.reg 33) (.reg 28)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 25) (.reg 25)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot] ; omega
  · change ParityCode.decode sc u x (.inc (.reg 26) (.reg 26)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 26) (.reg 26)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 27) (.reg 27)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 27) (.reg 27)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 28) (.reg 28)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.inc (.reg 28) (.reg 28)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.jump 203) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 6) (.ptr 6) (.ptr 6)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 20) (.ptr 20) (.ptr 20)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 21) (.ptr 21) (.ptr 21)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 22) (.ptr 22) (.ptr 22)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 23) (.ptr 23) (.ptr 23)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]
  · change ParityCode.decode sc u x (.minus (.ptr 24) (.ptr 24) (.ptr 24)) = .step y at e
    simp only [ParityCode.decode,Adr.atReg] at e
    all_goals cases e
    all_goals simp_all [ParityRectRun.idx,ParityRectRun.jump,ParityRectRun.fld,ParityMachine.put,
      slot]

omit [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem compare_window {u : Input F P} {x : Ctrl F P}
    (h : Safe u x) (p : x.pc=229 ∨ x.pc=231) :
    x.index 25<count u ∧ x.index 30<count u ∧
    x.index 28=slot (x.index 25) ∧ x.index 33=slot (x.index 30) := by
  obtain ⟨_,_,_,j,f,_,_,_,best,k,_,_⟩ := h
  have lim := k (by omega)
  exact ⟨j (by omega),lim,f (by omega),best (by omega)⟩

#print axioms step
end WordBootPivotInvariant
