import RollPower
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Semantics of the digit rotation. A batch coordinate remains independent
after every pass, even though it moves to another tape position. Linear
maps commute with finite weighted combinations after any number of passes.
-/
namespace RollModes
open Lean.Grind RollLayer RollPower RollScalar ParityBridge

variable {F : Type} {a b h u t i j L : Nat} {f : (Nat → F) → Nat → F} {c : Map}

def select (a h : Nat) (f : (Nat → F) → Nat → F) (w : Nat → F) (j i : Nat) :=
  f (fun r => w (r*a^h+i)) j

theorem unpack (b h t j : Nat) :
    t*b^(h+1)+j = (t*b + j/b^h)*b^h + j%b^h := by
  rw [Nat.pow_succ',←Nat.mul_assoc,Nat.add_mul,Nat.add_assoc,
    Nat.mul_comm (j/b^h),Nat.div_add_mod]

theorem slotIndex :
    i*(b*u) + (t*b+j) = b*(i*u+t)+j := by
  rw [Nat.mul_add,Nat.mul_left_comm i b,Nat.mul_comm t b,Nat.add_assoc]

variable [Field F] [DecidableEq F]

theorem batched (law : Law a b c f) {v w : Nat → F}
    (same : ∀ r, r<a^(h+1) → v (r*u+t) = w r)
    (hi : i<a^h) (hj : j<b) :
    transform b (a^h*u) f v (i*(b*u)+(t*b+j)) = select a h f w j i := by
  have pb : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  rw [slotIndex,transform,Nat.mul_add_div pb,Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj,select]
  apply respects law _ hj
  intro r hr
  have small : r*a^h+i<a^(h+1) := by rw [Nat.pow_succ'];exact address hr hi
  rw [←same _ small,Nat.add_mul,Nat.mul_assoc r,Nat.add_assoc]

/-- For each trailing batch coordinate `t`, accessing a stream of width
`u` is identical to running an isolated width-one transform. -/
theorem separate (law : Law a b c f) (pb : 0<b) (h : Nat)
    {v w : Nat → F} (same : ∀ r, r<a^h → v (r*u+t) = w r)
    (ht : t<u) (hj : j<b^h) :
    modes a b f h u v (t*b^h+j) = modes a b f h 1 w j := by
  induction h generalizing u t j v w with
  | zero =>
    have e : j=0 := by rw [Nat.pow_zero] at hj;omega
    simpa [modes,e] using same 0 (by simp)
  | succ h ih =>
    have base := Nat.pow_pos (n:=h) pb
    have digit : j/b^h < b := by rw [Nat.pow_succ] at hj;exact Nat.div_lt_of_lt_mul hj
    have tail := Nat.mod_lt j base
    have left : t*b+j/b^h < b*u := by rw [Nat.mul_comm b u];exact address ht digit
    have right : 0*b+j/b^h < b*1 := by simp [digit]
    have src (r : Nat) (_ : r<a^(h+1)) : w (r*1+0)=w r := by simp
    let mid := select a h f w (j/b^h)
    have l := ih (v:=transform b (a^h*u) f v) (w:=mid)
      (fun _ hi => batched law same hi digit) left tail
    have r := ih (v:=transform b (a^h*1) f w) (w:=mid)
      (fun _ hi => batched law src hi digit) right tail
    rw [modes,modes,unpack b h t j,l]
    have z : (0*b+j/b^h)*b^h+j%b^h = j := by
      simpa using (unpack b h 0 j).symm
    rw [z] at r
    exact r.symm

theorem leading (law : Law a b c f) (pb : 0<b) (v : Nat → F) (hi : i<b) (hj : j<b^h) :
    modes a b f (h+1) 1 v (i*b^h+j) = modes a b f h 1 (select a h f v i) j := by
  rw [modes]
  apply separate law pb h _ (by simpa using hi : i<b*1) hj
  intro r small
  have same (q : Nat) (_ : q<a^(h+1)) : v (q*1+0)=v q := by simp
  simpa only [Nat.zero_mul,Nat.zero_add] using
    batched (u:=1) (t:=0) law same small hi

def Linear (f : (Nat → F) → Nat → F) :=
  ∀ (xs : List Nat) (w : Nat → F) (v : Nat → Nat → F) (j : Nat),
    f (fun i => lin xs (fun k => w k * v k i)) j =
    lin xs (fun k => w k * f (v k) j)

omit [DecidableEq F] in
theorem combinations (linear : Linear f) (xs : List Nat) (w : Nat → F)
    (v : Nat → Nat → F) (h u j : Nat) :
    modes a b f h u (fun i => lin xs (fun k => w k * v k i)) j =
      lin xs (fun k => w k * modes a b f h u (v k) j) := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    simp only [modes]
    have rotated :
        transform b (a^h*u) f (fun i => lin xs (fun k => w k * v k i)) =
          fun i => lin xs (fun k => w k * transform b (a^h*u) f (v k) i) := by
      funext i
      exact linear xs w (fun k r => v k (r*(a^h*u)+i/b)) (i%b)
    rw [rotated]
    exact ih _ _

omit [DecidableEq F] in
theorem sum_linear (index : List Nat) (coef : Nat → Nat → F) :
    Linear (fun v z => lin index (fun j => coef z j * v j)) := by
  intro xs w v z
  simp only [←lin_left]
  rw [swap_lin]
  apply congr_lin
  intro i _
  apply congr_lin
  intro j _
  grind

#print axioms separate
#print axioms leading
#print axioms combinations
#print axioms sum_linear
end RollModes
