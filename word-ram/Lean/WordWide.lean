import WordRAMRows
namespace WordWide
open WordRAM
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

/-- Running value of a little-endian unsigned binary file. -/
def low (f : Nat→Int) : Nat→Int
  | 0 => 0
  | k+1 => low f k + f k * 2^k

def Bit (z : Int) := z=0 ∨ z=1

def File (n : Nat) (x : Int) (f : Nat→Int) :=
  (∀ k<n+1, Bit (f k)) ∧ low f (n+1)=x+2^n

theorem existsLow {k : Nat} {z : Int} (lo : 0≤z) (hi : z<2^k) :
    ∃ f, (∀ i<k, Bit (f i)) ∧ low f k=z := by
  induction k generalizing z with
  | zero =>
    rw [Int.pow_zero] at hi
    exact ⟨fun _=>0,by simp,by rw [low];omega⟩
  | succ k ih =>
    rw [Int.pow_succ] at hi
    let d : Int := if z < 2^k then 0 else 1
    obtain ⟨f,ok,r⟩ := ih (z:=z-d*2^k) (by unfold d; split <;> simp <;> omega)
      (by unfold d; split <;> simp <;> omega)
    let g := fun i => if i=k then d else f i
    have h : ∀ j≤k,low g j=low f j := by
      intro j
      induction j with
      | zero => exact fun _=>rfl
      | succ j ih =>
        intro b
        rw [low,low,ih (by omega),show g j=f j from ite_eq_right (by omega)]
    refine ⟨g,?_,?_⟩
    · intro i m
      unfold g;split
      · unfold d Bit;split <;> simp
      exact ok i (by omega)
    rw [low,h k (Nat.le_refl _),r,show g k=d from ite_eq_left rfl];omega

theorem fileExists {n : Nat} {z : Int} (h : Fits n z) : ∃ f,File n z f := by
  have i : (z.natAbs : Int)<2^n := by exact_mod_cast (show z.natAbs<2^n from h)
  exact existsLow (by omega) (by rw [Int.pow_succ];omega)

def delta (a b c d : Nat→Int) (k : Nat) := a k+b k-(c k+d k)

/-- A seven-state carry automaton. States −2,0,2 mean the normalized
prefix sum is exactly −1,0,1. Odd states are open intervals between
consecutive integers. -/
def Zone (w s z : Int) :=
  (z= -3 ∧ -2*w<s ∧ s< -w) ∨
  (z= -2 ∧ s= -w) ∨
  (z= -1 ∧ -w<s ∧ s<0) ∨
  (z=0 ∧ s=0) ∨
  (z=1 ∧ 0<s ∧ s<w) ∨
  (z=2 ∧ s=w) ∨
  (z=3 ∧ w<s ∧ s<2*w)

def rank (q : Int) : Int :=
  if q < -4 then -3 else if q= -4 then -2 else if q < 0 then -1
  else if q=0 then 0 else if q<4 then 1 else if q=4 then 2 else 3

theorem Zone.small {w s z : Int} (h : Zone w s z) : -3≤z ∧ z≤3 := by unfold Zone at h;omega

theorem Zone.step {w s z d : Int} (h : Zone w s z) (p : 0<w) (b : -2≤d ∧ d≤2) :
    Zone (2*w) (s+d*w) (rank (z+2*d)) := by
  have t : d= -2 ∨ d= -1 ∨ d=0 ∨ d=1 ∨ d=2 := by omega
  unfold Zone at *
  rcases h with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩ <;>
    rcases t with rfl|rfl|rfl|rfl|rfl <;> simp +decide <;> omega

theorem Zone.sign {w s z : Int} (h : Zone w s z) (p : 0<w) :
    (z≤0 ↔ s≤0) ∧ (z=0 ↔ s=0) := by unfold Zone at h;omega

#print axioms Zone.step
end WordWide

