import TensorTotal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One size-dependent program independent of the current field. The entire
finite list is compiled, evaluated with totalized inverses, then merged
per output cell. The losing branch need not satisfy any postcondition.
-/
namespace TensorChoose
open Lean.Grind TensorTape TensorForms TensorTotal ParityMachine
attribute [local instance] Semiring.natCast Ring.intCast

variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq J]

def pos (i : J) : List J → Nat
  | [] => 0
  | j::js => if i=j then 0 else 1+pos i js

def cells (c z : Nat) (a b : J → Nat) (xs : List J) : List Action :=
  xs.map (fun j => Action.mux c z (a j) (b j))

theorem store {m : Nat → F} {c z k : Nat} {a b : J → Nat} {xs : List J}
    (hc : c < k) (hz : z < k) (zero : m z = 0) (s : Prop) [Decidable s]
    (test : m c = 0 ↔ s) (v : J → F)
    (right : Live (fun j => j ∈ xs) (if s then a else b) k m v) :
    Live (fun j => j ∈ xs) (fun j => k+pos j xs) (k+xs.length)
      (applyAll (cells c z a b xs) k m) v := by
  induction xs generalizing k m with
  | nil => exact fun _ hi => (List.not_mem_nil hi).elim
  | cons i xs ih =>
    let x := total m (.mux c z (a i) (b i))
    let l := put m k x
    have lower (j) (hj : j < k) : l j = m j := by simp [l,put,Nat.ne_of_lt hj]
    have correct : x = v i := by
      obtain ⟨_,h⟩ := right i List.mem_cons_self
      by_cases e : s
      · simp [x,total,test.mpr e,zero,Semiring.add_zero]
        simpa only [if_pos e] using h
      simp [x,total,mt test.mp e,zero,Semiring.add_zero]
      simpa only [if_neg e] using h
    have sub : Live (fun j => j ∈ xs) (if s then a else b) (k+1) l v := by
      intro j hj
      obtain ⟨small,h⟩ := right j (List.mem_cons_of_mem _ hj)
      exact ⟨by omega,(lower _ small).trans h⟩
    have next := ih (k:=k+1) (by omega) (by omega) ((lower z hz).trans zero)
      (by rw [lower c hc]; exact test) sub
    intro j hj
    simp only [List.length_cons,pos]
    by_cases e : j=i
    · subst j
      rw [if_pos rfl,Nat.add_zero]
      refine ⟨by omega,?_⟩
      exact (TensorTotal.keep (cells c z a b xs) l (Nat.lt_succ_self k)).trans
        (by simp [l,put,correct])
    rw [if_neg e,←Nat.add_assoc,show k+(xs.length+1) = k+1+xs.length by omega]
    exact next j ((List.mem_cons.mp hj).resolve_left e)

def probe (p : Nat) : Plan I Unit := lift (nat p)
theorem probe_ok (p : Nat) (D : I → Prop) :
    Works (probe p) D (fun _ => True) (fun _ _ => (p:F)) := lifted (nat_ok p)

def pair (a b : Plan I J) : Plan I (Bool × J) where
  gen s k := a.gen s k ++ b.gen s (k+a.fee)
  ref s k i := if i.1 then a.ref s k i.2 else b.ref s (k+a.fee) i.2
  fee := a.fee+b.fee
  count s k := by simp [a.count,b.count]

def choose (p : Nat) (xs : List J) (a b : Plan I J) : Plan I J :=
  let ab := pair a b
  let probeA := probe (I:=I) p
  { gen := fun s k =>
      let base := k+ab.fee
      let flag := probeA.ref s base ()
      let z := base+probeA.fee
      ab.gen s k ++ probeA.gen s base ++ [.raw (.minus flag flag)] ++
        cells flag z (fun i => ab.ref s k (true,i)) (fun i => ab.ref s k (false,i)) xs
    ref := fun _ k i => k+ab.fee+probeA.fee+1+pos i xs
    fee := ab.fee+probeA.fee+1+xs.length
    count := fun s k => by simp [ab.count,probeA.count,cells,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] }

variable {a b : Plan I J} {D : I → Prop} {xs : List J} {f : (I → F) → J → F}

omit [DecidableEq J] in
theorem pair_ok (s : I → Nat) (k : Nat) (m : Nat → F) (v : I → F) (live : Live D s k m v)
    (p : Nat) (left : (p:F)=0 → Works a D (fun i => i ∈ xs) f)
    (right : (p:F)≠0 → Works b D (fun i => i ∈ xs) f) :
    Live (fun i => i ∈ xs)
      (if (p:F)=0 then (fun i => (pair a b).ref s k (true,i))
       else (fun i => (pair a b).ref s k (false,i))) (k+(pair a b).fee)
      (applyAll ((pair a b).gen s k) k m) (f v) := by
  simp only [pair,TensorTotal.append,a.count,if_true,Bool.false_eq_true,if_false]
  rw [←Nat.add_assoc]
  by_cases z : (p:F)=0
  · rw [if_pos z]
    intro i hi
    obtain ⟨small,h⟩ := left z s k m v live i hi
    exact ⟨Nat.lt_of_lt_of_le small (Nat.le_add_right _ _),(TensorTotal.keep _ _ small).trans h⟩
  rw [if_neg z]
  apply right z
  intro i hi
  obtain ⟨small,h⟩ := live i hi
  exact ⟨by omega,(TensorTotal.keep _ _ small).trans h⟩

theorem choose_ok (p : Nat) (left : (p:F)=0 → Works a D (fun i => i ∈ xs) f)
    (right : (p:F)≠0 → Works b D (fun i => i ∈ xs) f) :
    Works (choose p xs a b) D (fun i => i ∈ xs) f := by
  intro s k m v live
  let ab := pair a b
  let pr := probe (I:=I) p
  let base := k+ab.fee
  let flag := pr.ref s base ()
  let z := base+pr.fee
  let w := applyAll (ab.gen s k) k m
  let u := applyAll (pr.gen s base) base w
  let l := put u z (total u (.raw (.minus flag flag)))
  have test : flag < z ∧ u flag = (p:F) :=
    probe_ok p (fun _ : I => False) s base w (fun _ => 0) (fun _ h => h.elim) () trivial
  have lower (i) (hi : i < z) : l i = u i := by simp [l,put,Nat.ne_of_lt hi]
  have zero : l z = 0 := by
    simp [l,put,total,eval]
    grind
  have eq : l flag = 0 ↔ (p:F)=0 := by rw [lower flag test.1,test.2]
  let yesPtr := fun i => ab.ref s k (true,i)
  let noPtr := fun i => ab.ref s k (false,i)
  have rightValue : Live (fun i => i ∈ xs) (if (p:F)=0 then yesPtr else noPtr) (z+1) l (f v) := by
    intro i hi
    obtain ⟨small,h⟩ := pair_ok s k m v live p left right i hi
    change _ < base at small
    have bigger : base ≤ z := Nat.le_add_right _ _
    exact ⟨by unfold yesPtr noPtr ab at *; omega,
      (lower _ (Nat.lt_of_lt_of_le small bigger)).trans ((TensorTotal.keep _ _ small).trans h)⟩
  have done := store (k:=z+1) (by exact Nat.lt_succ_of_lt test.1) (Nat.lt_succ_self z)
    zero _ eq (f v) rightValue
  change Live _ (fun i => z+1+pos i xs) (k+(ab.fee+pr.fee+1+xs.length))
    (applyAll (ab.gen s k ++ pr.gen s base ++ [.raw (.minus flag flag)] ++
      cells flag z yesPtr noPtr xs) k m) _
  rw [TensorTotal.append,List.length_append,List.length_append,ab.count,pr.count,
    List.length_singleton,TensorTotal.append,List.length_append,ab.count,pr.count,
    TensorTotal.append,ab.count,applyAll,applyAll]
  simp only [←Nat.add_assoc]
  exact done

theorem choose_fee (a b : Plan I J) (p : Nat) (xs : List J) :
    (choose p xs a b).fee = a.fee+b.fee+(2*p+3)+1+xs.length := by
  change a.fee+b.fee+(nat (I:=I) p).fee+1+xs.length = _
  rw [nat_fee]

#print axioms store
#print axioms probe_ok
#print axioms pair_ok
#print axioms choose_ok
#print axioms choose_fee
end TensorChoose
