import PortEpochRung
/-! Uniform price reader: iterative fixed code, no digit or order oracle. -/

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

def labels (sc : Scalars P) (n : Nat) (p : P) :=
  ends ((PortChart.Exit.Slice.reader sc n p).map ParityCode.pair)

def pick := fork (.cost (.reg 11) (.reg 10)) (takePair true)
  (fork (.cost (.reg 10) (.reg 12)) (takePair false) skip)
def digit := reduce ;;ₚ pick
def all := loop (.le 30 10) digit
def readDigits := start ;;ₚ all

theorem pickRun (u : Input F P) (h : Down sc x n p₀) (lo : 128≤x.index 23) :
    ∃ y L p, Runs sc u pick x y 11 ∧ Print x y L 30 34 ∧ Row sc y n p ∧
      labels sc (n+1) p₀=L++labels sc n p := by
  by_cases a : tag sc n≤p₀
  · obtain ⟨y,r,s,k⟩:=takeRun u h lo true
    have yes : test x (.cost (.reg 11) (.reg 10)) := by
      change x.value 11≤x.value 10; rw [h.weight,h.cur];exact a
    refine ⟨_,_,_,(Runs.yes yes r _).mono (by decide),s,k,?_⟩
    rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_left a];rfl
  have no : ¬test x (.cost (.reg 11) (.reg 10)) := by
    change ¬x.value 11≤x.value 10;rw [h.weight,h.cur];exact a
  by_cases b : p₀≤ -tag sc n
  · obtain ⟨y,r,s,k⟩:=takeRun u h lo false
    have yes : test x (.cost (.reg 10) (.reg 12)) := by
      change x.value 10≤x.value 12; rw [h.cur,h.neg];exact b
    refine ⟨_,_,_,(Runs.no no (Runs.yes yes r _) _).mono (by decide),s,k,?_⟩
    rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_right a,ite_eq_left b];rfl
  have none : ¬test x (.cost (.reg 10) (.reg 12)) := by
    change ¬x.value 10≤x.value 12;rw [h.cur,h.neg];exact b
  refine ⟨x,[],p₀,(Runs.no no (Runs.no none (Runs.skip _ _ _) _) _).mono (by decide),
    Print.refl _ _ _,h.toRow,?_⟩
  rw [labels,PortChart.Exit.Slice.reader];rw [ite_eq_right a,ite_eq_right b];rfl

theorem allRun (u : Input F P) (h : Row sc x n p₀) (lo : 128≤x.index 23) (zero : x.index 10=0) :
    ∃ y, Runs sc u all x y (26*n+1) ∧ Print x y (labels sc n p₀) 30 34 := by
  induction n generalizing x p₀ with
  | zero =>
    have z : test x (.le 30 10) := by change x.index 30≤x.index 10;rw [h.cnt,zero];omega
    exact ⟨_,Runs.stop _ _ z _,Print.refl _ _ _⟩
  | succ n ih =>
    have nz : ¬test x (.le 30 10) := by change ¬x.index 30≤x.index 10;rw [h.cnt,zero];omega
    obtain ⟨v,r,d,a⟩:=reduceRun u h lo
    obtain ⟨w,L,p,s,k,b,e⟩:=pickRun u a (by rw [d.endAt];omega)
    have f : Print x w L 30 34:=d.join k lo
    obtain ⟨y,t,g⟩:=ih b (by rw [f.endAt];omega)
      ((f.low lo 10 (by decide) (by decide) (by decide) (by decide)).trans zero)
    rw [e]
    exact ⟨_,(Runs.again nz (r.seq s) t).mono (by omega),f.join g lo⟩

theorem readRun (sc : Scalars P) (u : Input F P) (lo : 128≤x.index 23) (zero : x.index 10=0) :
    ∃ y, Runs sc u readDigits x y (36*x.index 13+5) ∧
      Print x y (labels sc (x.index 13) (x.value 10)) 30 34 := by
  have row : Row sc (prep x sc (x.index 13)) (x.index 13) (x.value 10) := ⟨rfl,rfl,rfl,rfl⟩
  have s : Print x (prep x sc (x.index 13)) [] 30 34 := by
    refine Print.empty ⟨rfl,rfl,?_⟩ ?_
    · intro i h;exact ite_eq_right (show i≠11 by omega)
    · intro i h;unfold prep;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)];rfl
  obtain ⟨y,t,h⟩:=allRun u row lo zero
  exact ⟨_,((startRun sc u x).seq t).mono (by omega),s.join h lo⟩

#print axioms readRun

end PortEpoch.Physical.Reader

