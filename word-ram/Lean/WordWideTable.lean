import WordWide
namespace WordWide
open WordRAM
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
variable {b n t : Nat} {h : Mem b} {ρ : Env b} {x : Expr} {v : Int}

def multiple (unit : Reg) : Nat → Expr
  | 0 => .zero
  | k+1 => .add (multiple unit k) (.reg unit)

def lit (z : Int) := multiple (if z < 0 then .scale else .labels) z.natAbs

def table (f : Int→Int) (x : Expr) (a : Int) : Nat → Expr
  | 0 => .zero
  | k+1 => .test (.add x (lit (-a))) (lit (f a)) (table f x (a+1) k)

structure Constants (ρ : Env b) : Prop where
  one : atReg ρ .labels 1
  neg : atReg ρ .scale (-1)
  space : Small b 16

theorem Constants.fits {z : Int} (s : Constants ρ) (bound : -16≤z ∧ z≤16) :
    Fits b z := s.space.down (by omega)

theorem Constants.mult {i : Reg} (s : Constants ρ) (k : Nat) (lim : k≤16)
    (unit : atReg ρ i v) (sign : v=1 ∨ v= -1) :
    Eval h ρ (multiple i k) (k*v) (1+2*k) := by
  induction k with
  | zero => simp [multiple];exact .zero
  | succ k ih =>
    rw [multiple,show 1+2*(k+1)=1+2*k+1+1 by omega,
        show ((k+1:Nat):Int)*v=k*v+v by simp [Int.add_mul]]
    exact .add (ih (by omega)) (var_read unit) (s.fits (by rcases sign with rfl|rfl <;> simp <;> omega))

theorem Constants.literal (s : Constants ρ) (z : Int) (lim : -7≤z ∧ z≤7) :
    Eval h ρ (lit z) z (1+2*z.natAbs) := by
  unfold lit
  split
  · have g := s.mult (h:=h) z.natAbs (by omega) s.neg (.inr rfl)
    rw [show (z.natAbs:Int)*(-1)=z by omega] at g
    exact g
  have g := s.mult (h:=h) z.natAbs (by omega) s.one (.inl rfl)
  rw [show (z.natAbs:Int)*1=z by omega] at g
  exact g

theorem Constants.lookup (s : Constants ρ) (e : Eval h ρ x v t)
    (f : Int→Int) (size : ∀ z,-3≤f z ∧ f z≤3) (a : Int)
    (room : -7≤a ∧ a≤v ∧ v≤7 ∧ v<a+n) :
    ∃ q, Eval h ρ (table f x a n) (f v) q ∧ q≤n*(t+17)+7 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [table,Nat.succ_mul]
    have l := s.literal (h:=h) (-a) (by omega)
    have d := Eval.add e l (s.fits (by omega))
    by_cases eq : v=a
    · subst a
      rw [show v+ -v=0 by omega] at d
      have val := s.literal (h:=h) (f v) (by have := size v;omega)
      exact ⟨_,.yes d val,by have := size v;omega⟩
    obtain ⟨_,r,le⟩ := ih (a+1) (by omega)
    exact ⟨_,.no d (by omega) r,by omega⟩

theorem ranked (s : Constants ρ) (e : Eval h ρ x v t) (ok : -7≤v ∧ v≤7) :
    ∃ q, Eval h ρ (table rank x (-7) 15) (rank v) q ∧ q≤15*(t+17)+7 := by
  apply s.lookup e rank _ (-7) (by omega)
  intro z
  unfold rank
  repeat' first | split | decide

#print axioms ranked
end WordWide

