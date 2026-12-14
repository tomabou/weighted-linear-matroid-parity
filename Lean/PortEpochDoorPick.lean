import PortEpochDoorMask
/-! Sign bit and stored real-indicator pair; only native arithmetic. -/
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

variable {p₀ : P}
namespace Bit


def item (n : Nat) (yes : Bool) := if yes then [2*n,2*n+1] else []
def assign (pos : Bool) := block [adjust pos] ;;ₚ block (store 1)
def pulse := fork (.cost (.reg 11) (.reg 10)) (assign true)
  (fork (.cost (.reg 10) (.reg 12)) (assign false) (block (store 0)))

structure Output (sc : Scalars P) (x y : Ctrl F P) (B n : Nat) (p₀ p : P)
    (v : Bool) : Prop extends Along x y B (B+2) where
  bit : y.index B=v.toNat
  bit' : y.index (B+1)=v.toNat
  cur : y.index 23=B
  row : Row sc y n p
  list : labels sc (n+1) p₀=item n v ++ labels sc n p

theorem assignRun (u : Input F P) (h : Down sc x n p₀) (lo : 128≤B) (end0 : x.index 23=B+2)
    (pos : Bool)
    (yes : labels sc (n+1) p₀=item n true ++ labels sc n (changeBy pos p₀ (tag sc n))) :
    ∃ y, Runs sc u (assign pos) x y 6 ∧ Output sc x y B n p₀ (changeBy pos p₀ (tag sc n)) true := by
  let a:=setV x 10 (changeBy pos (x.value 10) (x.value 11))
  have ra : Runs sc u (block [adjust pos]) x a 1 := by
    have g := straight sc u x [adjust pos]
    cases pos <;> simp only [adjust,↓reduceIte,Bool.false_eq_true,after,act,Adr.atReg,h.dbl,←h.weight] at g <;>
      exact g
  have fixed : Print x a [] 30 34 := localV x (i:=10) (by decide) _
  obtain ⟨y,s,w,ptr,out,pair,val,ct,ln⟩:=storeRun sc u (x:=a) end0 lo 1
  refine ⟨_,ra.seq s,⟨⟨fixed.toSame.trans w.toSame,w.keep⟩,out,pair,ptr,
    ⟨ct.trans h.cnt,ln.trans h.line,?_,?_⟩,yes⟩⟩
  · rw [val]
    change changeBy pos (x.value 10) (x.value 11)=_
    rw [h.cur,h.weight]
  · rw [val];exact h.weight

theorem pulseRun (u : Input F P) (h : Down sc x n p₀) (lo : 128≤B) (end0 : x.index 23=B+2) :
    ∃ y p v, Runs sc u pulse x y 10 ∧ Output sc x y B n p₀ p v := by
  by_cases a : tag sc n≤p₀
  · have yes : test x (.cost (.reg 11) (.reg 10)) := by
      change x.value 11≤x.value 10; rw [h.weight,h.cur];exact a
    obtain ⟨y,r,s⟩:=assignRun u h lo end0 true (by
      rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_left a];rfl)
    exact ⟨_,_,_,(Runs.yes yes r _).mono (by decide),s⟩
  have no : ¬test x (.cost (.reg 11) (.reg 10)) := by
    change ¬x.value 11≤x.value 10;rw [h.weight,h.cur];exact a
  by_cases b : p₀≤ -tag sc n
  · have yes : test x (.cost (.reg 10) (.reg 12)) := by
      change x.value 10≤x.value 12; rw [h.cur,h.neg];exact b
    obtain ⟨y,r,s⟩:=assignRun u h lo end0 false (by
      rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_right a,ite_eq_left b];rfl)
    exact ⟨_,_,_,(Runs.no no (Runs.yes yes r _) _).mono (by decide),s⟩
  have none : ¬test x (.cost (.reg 10) (.reg 12)) := by
    change ¬x.value 10≤x.value 12;rw [h.cur,h.neg];exact b
  obtain ⟨y,s,w,ptr,out,pair,val,ct,ln⟩:=storeRun sc u end0 lo 0
  refine ⟨_,p₀,false,(Runs.no no (Runs.no none s _) _).mono (by decide),w,out,pair,ptr,
    ⟨ct.trans h.cnt,ln.trans h.line,by rw [val];exact h.cur,by rw [val];exact h.weight⟩,?_⟩
  rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_right a,ite_eq_right b];rfl

#print axioms pulseRun
end Bit
end PortEpoch.Physical.Reader
