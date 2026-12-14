import RollPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The loop is independent of the vector length and recursion depth. -/
namespace RollWalk
open Lean.Grind RollCode RollSwap RollGauge RollPass

def left (rev : Bool) (h w : Nat) := if rev then w else h
def right (rev : Bool) (h w : Nat) := if rev then h else w

def loop (rev : Bool) (a b : Nat) := Cmd.loop 11 10 (body rev a b)
def cmd (rev : Bool) (a b : Nat) := beginCode rev a b ;;ₛ loop rev a b

def loopCost (a b N h : Nat) := h*(price a b N + 2) + 1
def cost (a b h : Nat) := beginCost a b h + loopCost a b ((a*b)^h) h

variable {F : Type} [Field F] [DecidableEq F]
  {x y z : Tape F} {a b h w N : Nat}

theorem step (rev : Bool) (pa : 0<a) (pb : 0<b) (eq : N=(a*b)^(h+1+w))
    (s : Level x a b N (left rev (h+1) w) (h+1)) :
    ∃ y, Runs (body rev a b) x y (price a b N) ∧ Saved x y ∧
      Level y a b N (left rev h (w+1)) h ∧
      Move x y a b (left rev (h+1) w) (right rev (h+1) w) (left rev h (w+1)) (right rev h (w+1)) := by
  cases rev
  · subst N
    exact down pa pb s
  · rw [show h+1+w=w+1+h by omega] at eq
    subst N
    exact up pa pb s

theorem walk (rev : Bool) (pa : 0<a) (pb : 0<b) (eq : N=(a*b)^(h+w))
    (s : Level x a b N (left rev h w) h) :
    ∃ y, Runs (loop rev a b) x y (loopCost a b N h) ∧ Saved x y ∧ Vector y N ∧
      Move x y a b (left rev h w) (right rev h w) (left rev 0 (h+w)) (right rev 0 (h+w)) := by
  induction h generalizing x w with
  | zero =>
    have test : x.ix 10 ≤ x.ix 11 := by rw [s.count,s.goal];exact Nat.le_refl _
    refine ⟨x,⟨_,.stop test,by simp [loopCost]⟩,
      ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl,fun _ _ _ => rfl⟩,s.toVector,?_⟩
    rw [Nat.zero_add]
    exact fun _ _ => rfl
  | succ h ih =>
    obtain ⟨z,⟨j,e,le⟩,f,q,m⟩ := step rev pa pb eq s
    have same : h+(w+1)=h+1+w := by omega
    obtain ⟨y,⟨k,g,ge⟩,r,v,t⟩ := ih (w:=w+1) (by rw [same,eq]) q
    have test : x.ix 11 < x.ix 10 := by rw [s.count,s.goal];omega
    rw [same] at t
    refine ⟨y,⟨_,.again test e g,?_⟩,f.trans r,v,fun i j => (t i j).trans (m i j)⟩
    unfold loopCost at *
    rw [Nat.succ_mul]
    omega

theorem execute (rev : Bool) (pa : 0<a) (pb : 0<b) (s : Vector x ((a*b)^h))
    (depth : x.ix 10=h) :
    ∃ y, Runs (cmd rev a b) x y (cost a b h) ∧ Saved x y ∧ Vector y ((a*b)^h) ∧
      Move x y a b (left rev h 0) (right rev h 0) (left rev 0 h) (right rev 0 h) := by
  obtain ⟨z,e,m,k,p,q,g⟩ := RollGauge.begin rev pa pb depth
  have stage : Level z a b ((a*b)^h) (left rev h 0) h := by
    refine ⟨⟨by rw [m];exact s.zero,by rw [k 0 (by decide)];exact s.low,?_,?_⟩,
      p,q,(k _ (by decide)).trans depth,g⟩
    · rw [k 0 (by decide),k 1 (by decide)];exact s.dim
    · rw [k 1 (by decide),k 2 (by decide)];exact s.space
  obtain ⟨y,f,r,v,t⟩ := walk rev pa pb (w:=0) rfl stage
  have keep : Saved x z := ⟨Nat.le_of_eq (k 0 (by decide)).symm,
      Nat.le_of_eq (k 2 (by decide)).symm,fun i hi => k i (by omega),
      fun _ _ _ => by rw [m]⟩
  refine ⟨y,e.seq f,keep.trans r,v,?_⟩
  intro i j
  have eq := t i j
  rw [k 0 (by decide),m] at eq
  exact eq

#print axioms step
#print axioms walk
#print axioms execute
end RollWalk
