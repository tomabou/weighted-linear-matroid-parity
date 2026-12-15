import Std
/-!
Exact lower and upper bounds on a sorted snapshot, including all repeated
and stale historical hits. Cost counts calls of the key predicate only.
The array contents, getLast? pivot and subranges are described by lists;
no linear traversal of a prefix is charged as a single RAM instruction.
-/
namespace WordFredman

variable {α : Type}
def prefixOK (p : α → Bool) (xs : List α) :=
  xs.Pairwise (fun a b => p b = true → p a = true)

def cut (p : α → Bool) : Nat → List α → Nat × Nat
  | 0,xs => ((xs.filter p).length,xs.length)
  | d+1,xs =>
    let m := (xs.length+1)/2
    match (xs.take m).getLast? with
    | none => (0,0)
    | some x =>
      if p x then
        let r := cut p d (xs.drop m)
        (m+r.1,r.2+1)
      else
        let l := cut p d (xs.take m)
        (l.1,l.2+1)

variable {xs : List α} {p : α → Bool} {d : Nat}
theorem cut_ok (fit : xs.length ≤ 2^d) (pre : prefixOK p xs) :
    (cut p d xs).1 = (xs.filter p).length ∧ (cut p d xs).2 ≤ d+1 := by
  induction d generalizing xs with
  | zero => exact ⟨rfl,by rw [Nat.pow_zero] at fit;exact fit⟩
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    let m := (xs.length+1)/2
    let l := xs.take m
    let r := xs.drop m
    have eq : l++r=xs := List.take_append_drop _ _
    have both : prefixOK p (l++r) := eq.symm ▸ pre
    obtain ⟨a,b,c⟩ := List.pairwise_append.mp both
    have count : l.length=m := by unfold l;rw [List.length_take];unfold m;omega
    have lh : l.length ≤ 2^d := by unfold m at count;omega
    have rh : r.length ≤ 2^d := by unfold r m;rw [List.length_drop];omega
    rw [cut]
    dsimp only
    cases last : l.getLast? with
    | none =>
      have n := congrArg List.length (List.getLast?_eq_none_iff.mp last)
      have z : xs=[] := by
        rw [List.length_nil,count] at n
        unfold m at n
        exact List.length_eq_zero_iff.mp (by omega)
      simp [z]
    | some x =>
      obtain ⟨ys,app⟩ := List.getLast?_eq_some_iff.mp last
      have mem : x ∈ l := by simp [app]
      dsimp only
      split
      next yes =>
        have all : l.filter p = l := by
          apply List.filter_eq_self.mpr
          intro t mt
          rw [app] at mt a
          rcases List.mem_append.mp mt with left|right
          · exact (List.pairwise_append.mp a).2.2 t left x List.mem_cons_self yes
          rw [List.mem_singleton] at right
          exact right.symm ▸ yes
        obtain ⟨u,v⟩ := ih rh b
        change m+(cut p d r).1 = _ ∧ (cut p d r).2+1 ≤ _
        refine ⟨?_,Nat.succ_le_succ v⟩
        rw [u];conv => rhs;rw [←eq,List.filter_append,all,List.length_append,count]
      next no =>
        have none : r.filter p = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro t mt h
          exact no (c _ mem t mt h)
        obtain ⟨u,v⟩ := ih lh a
        change (cut p d l).1 = _ ∧ (cut p d l).2+1 ≤ _
        refine ⟨?_,Nat.succ_le_succ v⟩
        rw [u]
        conv => rhs;rw [←eq,List.filter_append,none,List.append_nil]

theorem chunks (pre : prefixOK p xs) :
    xs.filter p ++ xs.filter (fun x => !p x) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp pre
    have eq := ih b
    cases h : p x with
    | true => simp [h,eq]
    | false =>
      have zero : xs.filter p=[] := List.filter_eq_nil_iff.mpr
        (fun y m hy => (by have := a _ m hy;simp [this] at h))
      simp [zero] at eq
      simp [h,zero];exact eq

theorem take_cut (fit : xs.length ≤ 2^d) (pre : prefixOK p xs) :
    xs.take (cut p d xs).1 = xs.filter p := by
  rw [(cut_ok fit pre).1]
  conv => lhs;arg 2;rw [←chunks pre]
  rw [List.take_left]

theorem drop_cut (fit : xs.length ≤ 2^d) (pre : prefixOK p xs) :
    xs.drop (cut p d xs).1 = xs.filter (fun x => !p x) := by
  rw [(cut_ok fit pre).1]
  conv => lhs;arg 2;rw [←chunks pre]
  rw [List.drop_left]

theorem before_cut {i : Nat} {x : α} (fit : xs.length ≤ 2^d)
    (pre : prefixOK p xs) (has : xs[i]?=some x) :
    i < (cut p d xs).1 ↔ p x=true := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp has
  constructor
  · intro h
    have m : xs[i] ∈ xs.take (cut p d xs).1 := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨i,by simp [h,List.getElem?_eq_getElem hi]⟩
    rw [take_cut fit pre] at m
    exact (List.mem_filter.mp m).2
  intro yes
  by_cases h : i < (cut p d xs).1
  · exact h
  have m : xs[i] ∈ xs.drop (cut p d xs).1 := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i-(cut p d xs).1,by
      rw [List.getElem?_drop,Nat.add_sub_of_le (by omega),List.getElem?_eq_getElem hi]⟩
  rw [drop_cut fit pre] at m
  have := (List.mem_filter.mp m).2
  simp [yes] at this


variable {P : Type} [LE P] [Std.IsLinearOrder P] [DecidableLE P] {f : α → P} {t : P}
def strict (f : α → P) (t : P) (x : α) := !decide (t ≤ f x)
def weak (f : α → P) (t : P) (x : α) := decide (f x ≤ t)

def interval (f : α → P) (t : P) (d : Nat) (xs : List α) :=
  let lo := cut (strict f t) d xs
  let hi := cut (weak f t) d xs
  ((xs.take hi.1).drop lo.1,lo.2+hi.2)

theorem lower (ord : xs.Pairwise (fun x y => f x ≤ f y)) (t : P) :
    prefixOK (strict f t) xs := by
  apply List.Pairwise.imp _ ord
  intro x y xy
  simp only [strict,Bool.not_eq_true',decide_eq_false_iff_not]
  exact fun h g => h (Std.le_trans g xy)

theorem upper (ord : xs.Pairwise (fun x y => f x ≤ f y)) (t : P) :
    prefixOK (weak f t) xs := by
  apply List.Pairwise.imp _ ord
  intro x y xy
  simp only [weak,decide_eq_true_eq]
  exact Std.le_trans xy

theorem interval_ok [DecidableEq P] (fit : xs.length ≤ 2^d)
    (ord : xs.Pairwise (fun x y => f x ≤ f y)) (t : P) :
    (interval f t d xs).1 = xs.filter (fun x => decide (f x = t)) ∧
    (interval f t d xs).2 ≤ 2*(d+1) := by
  have l := lower ord t
  have r := upper ord t
  refine ⟨?_,by
    dsimp only [interval]
    have := (cut_ok fit l).2
    have := (cut_ok fit r).2
    omega⟩
  dsimp only [interval]
  rw [take_cut fit r]
  have le := List.length_filter_le (weak f t) xs
  have fit' := Nat.le_trans le fit
  have l' : prefixOK (strict f t) (xs.filter (weak f t)) := List.Pairwise.filter _ l
  have eq : (cut (strict f t) d xs).1 =
      (cut (strict f t) d (xs.filter (weak f t))).1 := by
    rw [(cut_ok fit l).1,(cut_ok fit' l').1,List.filter_filter]
    congr 2
    funext x
    simp [strict,weak]
    grind
  rw [eq,drop_cut fit' l',List.filter_filter]
  congr 1
  funext x
  simp [strict,weak]
  grind

#print axioms interval_ok
#print axioms cut_ok
#print axioms before_cut
end WordFredman
