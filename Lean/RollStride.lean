import RollLoops
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Relocatable, fixed-instruction unary scale/divide and power.
The divisor is fixed and strictly positive; exact division is certified
by the shape, never postulated as a machine instruction. The source
exponent is an ordinary register. The d=1 case is included. -/
namespace RollStride
open Lean.Grind RollCode RollLoops ParityMachine

variable {F : Type} [Field F] [DecidableEq F] {u i j d q p : Nat}

def tick (u p d : Nat) := bump u p ;;ₛ bump (u+1) d
def changeBy (u j p d : Nat) :=
  ((.atom (.set u 0) ;;ₛ .atom (.set (u+1) 0)) ;;ₛ
    .loop u j (tick u p d)) ;;ₛ .atom (.mov j (u+1))

def div (u j d : Nat) := changeBy u j d 1
def mul (u j d : Nat) := changeBy u j 1 d
def raise (u i j d : Nat) :=
  (.atom (.set (u+2) 0) ;;ₛ .atom (.set j 1)) ;;ₛ
    .loop (u+2) i (mul u j d ;;ₛ .atom (.inc (u+2)))

structure Update (x y : Tape F) (u j value : Nat) : Prop where
  value : y.ix j = value
  mem : y.mem = x.mem
  fixed : ∀ l, l ≠ j → l<u ∨ u+3 ≤ l → y.ix l = x.ix l

structure Count (x : Tape F) (u p d k : Nat) (y : Tape F) : Prop where
  cursor : y.ix u = p*k
  acc : y.ix (u+1) = d*k
  mem : y.mem = x.mem
  fixed : ∀ l, l<u ∨ u+2 ≤ l → y.ix l = x.ix l

theorem scan (x : Tape F) (safeJ : j<u) (pos : 0<p) (chunks : x.ix j = p*q) (d : Nat) :
    ∃ y, Runs (changeBy u j p d) x y (q*(p+d+2)+4) ∧
      y.ix j = d*q ∧ y.mem = x.mem ∧ ∀ l, l ≠ j → l<u ∨ u+2 ≤ l → y.ix l = x.ix l := by
  let w := act (act x (.set u 0)) (.set (u+1) 0)
  have init : Count x u p d 0 w := by
    refine ⟨?_,?_,rfl,?_⟩
    · simp [w,act,setI,put]
    · simp [w,act,setI,put]
    intro l hl
    simp [w,act,setI,put,show l≠u by omega,show l≠u+1 by omega]
  have advance (k : Nat) (lt : k<q) (z : Tape F) (s : Count x u p d k z) :
      z.ix u < z.ix j ∧ ∃ y, Runs (tick u p d) z y (p+d) ∧ Count x u p d (k+1) y := by
    have small : z.ix u < z.ix j := by
      rw [s.cursor,s.fixed j (Or.inl safeJ),chunks]
      exact Nat.mul_lt_mul_of_pos_left lt pos
    let a := setI z u (z.ix u+p)
    have same : a.ix (u+1) = d*k := by simp [a,setI,put,s.acc]
    refine ⟨small,_,(incs z u p).seq (incs a (u+1) d),?_,?_,s.mem,?_⟩
    · simp [a,setI,put,s.cursor,Nat.mul_succ]
    · simp [setI,put,same,Nat.mul_succ]
    intro l hl
    simp [a,setI,put,show l≠u by omega,show l≠u+1 by omega,s.fixed l hl]
  obtain ⟨y,g,r⟩ := iterate (i:=u) (j:=j) (n:=q) (body:=tick u p d)
    (Count x u p d) init advance (fun y s => by
      rw [s.fixed j (Or.inl safeJ),s.cursor,chunks]; exact Nat.le_refl _)
  refine ⟨_,((((Runs.atom _ _).seq (Runs.atom _ _)).seq g).seq (Runs.atom _ _)).mono
    (by omega),?_,r.mem,?_⟩
  · simp [act,setI,put,r.acc]
  intro l ne hl
  simp [act,setI,put,ne,r.fixed l hl]

theorem quot (x : Tape F) (safeJ : j<u) (hd : 0<d) (exactDiv : x.ix j = d*q) :
    ∃ y, Runs (div u j d) x y (q*(d+3)+4) ∧ Update x y u j q := by
  obtain ⟨y,g,r,m,f⟩ := scan x safeJ hd exactDiv 1
  exact ⟨y,g,by simpa using r,m,fun l ne hl => f l ne (by omega)⟩

theorem grow (x : Tape F) (safeJ : j<u) (d : Nat) :
    ∃ y, Runs (mul u j d) x y (x.ix j*(d+3)+4) ∧
      y.ix j = d*x.ix j ∧ y.mem = x.mem ∧ ∀ l, l ≠ j → l<u ∨ u+2 ≤ l → y.ix l = x.ix l := by
  obtain ⟨y,g,r⟩ := scan (q:=x.ix j) x safeJ (by decide : 0<1) (by simp) d
  rw [Nat.add_comm 1 d] at g
  exact ⟨y,g,r⟩

structure Level (x : Tape F) (u j d k : Nat) (y : Tape F) : Prop extends
    Update x y u j (d^k) where
  cursor : y.ix (u+2) = k

theorem price (hd : 0<d) (h : Nat) :
    2+(h*(d^h*(d+3)+4+1+2)+1) ≤ (d+10)*(h+1)*d^h := by
  have one : 0<d^h := Nat.pow_pos hd
  have lim : d^h*(d+3)+4+1+2 ≤ d^h*(d+10) := by rw [Nat.mul_add,Nat.mul_add _ _ 10];omega
  have term := Nat.mul_le_mul_left h lim
  have eq : (d+10)*(h+1)*d^h = h*(d^h*(d+10))+d^h*(d+10) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one]
    ac_rfl
  have room : 3 ≤ d^h*(d+10) := by rw [Nat.mul_add];omega
  rw [eq];omega

theorem power (x : Tape F) (safeI : i<u) (safeJ : j<u) (ne : i≠j) (hd : 0<d) :
    ∃ y, Runs (raise u i j d) x y ((d+10)*(x.ix i+1)*d^(x.ix i)) ∧
      Update x y u j (d^x.ix i) := by
  let w := act (act x (.set (u+2) 0)) (.set j 1)
  have init : Level x u j d 0 w := by
    refine ⟨⟨?_,rfl,?_⟩,?_⟩
    · simp [w,act,setI,put]
    · intro l nl hl
      simp [w,act,setI,put,nl,show l≠u+2 by omega]
    · simp [w,act,setI,put,show u+2≠j by omega]
  have step (k : Nat) (lt : k<x.ix i) (z : Tape F) (s : Level x u j d k z) :
      z.ix (u+2)<z.ix i ∧ ∃ y, Runs (mul u j d ;;ₛ .atom (.inc (u+2))) z y
        (d^(x.ix i)*(d+3)+4+1) ∧ Level x u j d (k+1) y := by
    have small : z.ix (u+2)<z.ix i := by
      rw [s.cursor,s.fixed i ne (Or.inl safeI)]; exact lt
    obtain ⟨a,g,v,m,f⟩ := grow z safeJ d
    have le := Nat.mul_le_mul_right (d+3) (Nat.pow_le_pow_right hd (Nat.le_of_lt lt))
    refine ⟨small,_,(g.seq (Runs.atom _ _)).mono (by rw [s.value];omega),
      ⟨?_,m.trans s.mem,?_⟩,?_⟩
    · simp [act,setI,put,show j≠u+2 by omega,v,s.value,Nat.pow_succ']
    · intro l nl hl
      simp [act,setI,put,show l≠u+2 by omega,f l nl (by omega),s.fixed l nl hl]
    · simp [act,setI,put,f (u+2) (by omega) (by omega),s.cursor]
  obtain ⟨y,g,s⟩ := iterate (i:=u+2) (j:=i) (n:=x.ix i) (Level x u j d) init step
    (fun _ s => by rw [s.fixed i ne (Or.inl safeI),s.cursor];exact Nat.le_refl _)
  exact ⟨y,(((Runs.atom _ _).seq (Runs.atom _ _)).seq g).mono (price hd _),s.toUpdate⟩

#print axioms scan
#print axioms quot
#print axioms grow
#print axioms price
#print axioms power
end RollStride
