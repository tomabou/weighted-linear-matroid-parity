import PortChartSweep

/-! Unary register arithmetic programs. Addition and multiply-add are compiled to increments with exact costs; there is no machine-word sum or product primitive. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem ctrlEq (h : ∀ i, x.index i=y.index i) (p : x.pc=y.pc) (f : x.field=y.field)
    (v : x.value=y.value) (r : x.result=y.result) : x=y := by
  have := funext h
  cases x; cases y; simp_all

theorem set_eq (x : Ctrl F P) (d t : Nat) : (setI x d t).index d = t := ite_eq_left rfl
theorem set_ne (x : Ctrl F P) {d r : Nat} (t : Nat) (h : r ≠ d) :
    (setI x d t).index r = x.index r := ite_eq_right h
end

def incBy (d s : Nat) :=
  block [.lit 99 0] ;;ₚ loop (.le s 99) (block [.inc d,.inc 99])

def added (x : Ctrl F P) (d k : Nat) :=
  setI (setI x d (x.index d+k)) 99 k

theorem incRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (ds : i ≠ j) (di : i<98) (dj : j<98) :
    Runs sc u (incBy i j) x (added x i (x.index j)) (4*x.index j+2) := by
  have s : after sc x [.lit 99 0] = added x i 0 := by
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro k
    simp only [after,act,setI,added,put,Nat.add_zero]
    split <;> grind
  have p := straight sc u x [.lit 99 0]
  rw [s] at p
  let I (a : Nat) (y : Ctrl F P) := y = added x i a
  have step (a : Nat) (ha : a<x.index j) (y : Ctrl F P) (h : I a y) :
      ¬ test y (.le j 99) ∧ ∃ z, Runs sc u (block [.inc i,.inc 99]) y z 2 ∧ I (a+1) z := by
    change y = added x i a at h
    subst y
    refine ⟨?_,_,straight sc u _ [.inc i,.inc 99],?_⟩
    · rw [test,added,set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
      omega
    · refine ctrlEq ?_ rfl rfl rfl rfl
      intro k
      simp only [after,act,setI,added,put,ite_eq_right (show i≠99 by omega),ite_eq_right (show 99≠i by omega),ite_true]
      split <;> grind
  have stop (y : Ctrl F P) (h : I (x.index j) y) : test y (.le j 99) := by
    change y = added x i _ at h
    rw [h,test,added,set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    omega
  obtain ⟨z,q,e⟩ := iterate I (show I 0 (added x i 0) from rfl) step stop
  change z = added x i _ at e
  rw [e] at q
  exact (p.seq q).mono (by change 1 + (x.index j*(2+2)+1) ≤ _;omega)

def mac (d s t : Nat) :=
  block [.lit 98 0,.mov 99 t] ;;ₚ loop (.le s 98) (incBy d t ;;ₚ block [.inc 98])

def multiplied (x : Ctrl F P) (d t k : Nat) :=
  setI (setI (setI x d (x.index d+k*x.index t)) 98 k) 99 (x.index t)

theorem macRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (ds : i≠j) (dt : i≠k) (di : i<98) (dj : j<98) (dk : k<98) :
    Runs sc u (mac i j k) x (multiplied x i k (x.index j)) (x.index j*(4*x.index k+5)+3) := by
  have s : after sc x [.lit 98 0,.mov 99 k] = multiplied x i k 0 := by
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro a
    simp only [after,act,setI,multiplied,put,Nat.zero_mul,Nat.add_zero,ite_eq_right (show k≠98 by omega)]
    split <;> grind
  have p := straight sc u x [.lit 98 0,.mov 99 k]
  rw [s] at p
  let I (a : Nat) (y : Ctrl F P) := y = multiplied x i k a
  have js (a : Nat) : (multiplied x i k a).index j = x.index j := by
    rw [multiplied,set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have ks (a : Nat) : (multiplied x i k a).index k = x.index k := by
    rw [multiplied,set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have aa (a : Nat) : (multiplied x i k a).index 98 = a := by
    rw [multiplied,set_ne _ _ (by decide),set_eq]
  have step (a : Nat) (ha : a<x.index j) (y : Ctrl F P) (h : I a y) :
      ¬test y (.le j 98) ∧ ∃ z, Runs sc u (incBy i k ;;ₚ block [.inc 98]) y z (4*x.index k+3)
      ∧ I (a+1) z := by
    change y = multiplied x i k a at h
    subst y
    have r := incRun sc u (multiplied x i k a) dt di dk
    rw [ks] at r
    refine ⟨by rw [test,js,aa];omega,_,r.seq (straight sc u _ [.inc 98]),?_⟩
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro l
    simp only [after,act,setI,added,multiplied,put,Nat.succ_mul,ite_eq_right (show i≠98 by omega),
      ite_eq_right (show i≠99 by omega),ite_eq_right (show 98≠i by omega),ite_true]
    split <;> grind
  have stop (y : Ctrl F P) (h : I (x.index j) y) : test y (.le j 98) := by
    change y = multiplied x i k _ at h
    rw [h,test,js,aa];omega
  obtain ⟨z,q,e⟩ := iterate I (show I 0 (multiplied x i k 0) from rfl) step stop
  change z = multiplied x i k _ at e
  rw [e] at q
  exact (p.seq q).mono (by change 2 + (x.index j*(4*x.index k+5)+1) ≤ _;omega)

end PortChart

