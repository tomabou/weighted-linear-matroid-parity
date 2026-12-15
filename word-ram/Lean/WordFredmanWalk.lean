import Std
/-!
Ordered block staircase for exact pair-sum target queries. Rows (senders)
descend *strictly across blocks*, columns (partners) ascend weakly. Minima
and all order facts concern historical keys, not just currently active keys.
The only scalar decision at an interior step is against the minimum of
the tile one column to the right. No comparison of sums across two
arbitrary tiles is required.
-/
namespace WordFredman
open Lean.Grind

abbrev Cell := Nat × Nat

def walk (p q : Nat) (right : Nat → Nat → Bool) : Nat → Nat → Nat → List Cell
  | 0, _, _ => []
  | k+1,i,j =>
    if i < p ∧ j < q then
      (i,j) :: (if j+1 < q && right i (j+1) then walk p q right k i (j+1)
                else walk p q right k (i+1) j)
    else []

variable {p q i j x y k : Nat} {right : Nat → Nat → Bool}

theorem bounded (h : (x,y) ∈ walk p q right k i j) :
    i ≤ x ∧ x < p ∧ j ≤ y ∧ y < q := by
  induction k generalizing i j with
  | zero => simp [walk] at h
  | succ k ih =>
    rw [walk] at h
    split at h
    · rcases List.mem_cons.mp h with e|m
      · cases e;omega
      split at m <;> have := ih m <;> omega
    simp at h

theorem simple (p q k i j : Nat) (right : Nat → Nat → Bool) :
    (walk p q right k i j).Nodup ∧ (walk p q right k i j).length ≤ k := by
  induction k generalizing i j with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    split
    · rw [List.nodup_cons,List.length_cons]
      split
      · refine ⟨⟨fun m => ?_,(ih i (j+1)).1⟩,Nat.succ_le_succ (ih i (j+1)).2⟩
        have := bounded m;omega
      refine ⟨⟨fun m => ?_,(ih (i+1) j).1⟩,Nat.succ_le_succ (ih (i+1) j).2⟩
      have := bounded m;omega
    simp

theorem covered (fuel : p+q ≤ k+i+j)
    (u : i ≤ x) (v : j ≤ y) (a : x < p) (b : y < q)
    (row : ∀ c, c ≤ y → right x c = true)
    (diag : ∀ r, r < x → y+1 < q → right r (y+1) = false) :
    (x,y) ∈ walk p q right k i j := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [walk,ite_eq_left (show i < p ∧ j < q by omega), List.mem_cons]
    by_cases same : (x,y) = (i,j)
    · exact Or.inl same
    right
    simp only [Prod.mk.injEq] at same
    split
    next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      apply ih (by omega) u
      by_cases eq : j=y
      · subst j
        have := diag i (by omega) h.1
        simp [this] at h
      omega
    next h =>
      apply ih (by omega) _ v
      by_cases eq : i=x
      · subst i
        simp [row (j+1) (by omega),show j+1 < q by omega] at h
      omega

variable {P : Type} [IntModule P] [LE P] [Std.IsLinearOrder P] [OrderedAdd P]
  [LT P] [Std.LawfulOrderLT P] [DecidableLE P]

/-- A sparse collection of block memberships and static lower endpoints.
Each historical sender key is assigned to one descending block and each
historical partner key to one ascending block. -/
structure Axis (P : Type) where
  amount : Nat → P
  lower : Nat → P
  block : Nat → Nat
  keys : List Nat
  count : Nat

variable {A H : Axis P} {u v : Nat}

structure Ordered (A H : Axis P) : Prop where
  rows : ∀ u ∈ A.keys, A.block u < A.count
  cols : ∀ v ∈ H.keys, H.block v < H.count
  rowMin : ∀ u ∈ A.keys, A.lower (A.block u) ≤ A.amount u
  colMin : ∀ v ∈ H.keys, ∀ j ≤ H.block v, H.lower j ≤ H.amount v
  rowGap : ∀ u ∈ A.keys, ∀ i < A.block u, A.amount u < A.lower i
  colGap : ∀ v ∈ H.keys, H.block v+1 < H.count → H.amount v ≤ H.lower (H.block v+1)

def go (A H : Axis P) (t : P) (i j : Nat) : Bool := decide (A.lower i + H.lower j ≤ t)

def route (A H : Axis P) (t : P) :=
  walk A.count H.count (go A H t) (A.count+H.count) 0 0

theorem route_ok (o : Ordered A H) (m : u ∈ A.keys) (n : v ∈ H.keys)
    (t : P) (hit : A.amount u + H.amount v = t) :
    (A.block u,H.block v) ∈ route A H t := by
  apply covered (by omega) (Nat.zero_le _) (Nat.zero_le _) (o.rows _ m) (o.cols _ n)
  · intro c h
    apply _root_.decide_eq_true
    have := o.rowMin u m
    have := o.colMin v n c h
    grind
  intro r h inb
  apply _root_.decide_eq_false
  have := o.rowGap u m r h
  have := o.colGap v n inb
  grind

omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem route_size (A H : Axis P) (t : P) :
    (route A H t).Nodup ∧ (route A H t).length ≤ A.count+H.count :=
  simple _ _ _ _ _ _


section Reports
set_option linter.unusedSectionVars false
variable {t : P} {tiles : Cell → List Cell}
def value (A H : Axis P) (z : Cell) := A.amount z.1 + H.amount z.2

structure Index (A H : Axis P) (tiles : Cell → List Cell) : Prop where
  once : ∀ c, (tiles c).Nodup
  exact : ∀ c z, z ∈ tiles c ↔ z.1 ∈ A.keys ∧ z.2 ∈ H.keys ∧ (A.block z.1,H.block z.2)=c

def report [DecidableEq P] (A H : Axis P) (tiles : Cell → List Cell) (t : P) :=
  ((route A H t).flatMap tiles).filter (fun z => decide (value A H z = t))

theorem flat_once {α β : Type} {L : List α} {M : α → List β}
    (fresh : L.Nodup) (one : ∀ a, (M a).Nodup)
    (disj : ∀ a b z, z ∈ M a → z ∈ M b → a=b) : (L.flatMap M).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp fresh
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨one x,ih d,?_⟩
    intro a m b e eq
    subst b
    obtain ⟨y,yL,r⟩ := List.mem_flatMap.mp e
    exact n ((disj x y _ m r).symm ▸ yL)

variable [DecidableEq P]
theorem report_ok (o : Ordered A H) (I : Index A H tiles) (z : Cell) :
    z ∈ report A H tiles t ↔ z.1 ∈ A.keys ∧ z.2 ∈ H.keys ∧ value A H z = t := by
  simp only [report,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c,_,m⟩,hit⟩
    obtain ⟨u,v,_⟩ := (I.exact _ _).mp m
    exact ⟨u,v,hit⟩
  rintro ⟨u,v,hit⟩
  exact ⟨⟨_,route_ok o u v _ hit,(I.exact _ _).mpr ⟨u,v,rfl⟩⟩,hit⟩

def UniqueKeys (A : Axis P) :=
  ∀ u ∈ A.keys, ∀ w ∈ A.keys, A.amount u = A.amount w → u=w

theorem history (o : Ordered A H) (I : Index A H tiles) (uniq : UniqueKeys A) (t : P) :
    ((report A H tiles t).map Prod.snd).Nodup ∧
    (report A H tiles t).length ≤ H.keys.length := by
  have once : (report A H tiles t).Nodup := by
    apply List.Pairwise.filter
    apply flat_once (route_size _ _ _).1 I.once
    intro c d z m n
    exact ((I.exact _ _).mp m).2.2.symm.trans ((I.exact _ _).mp n).2.2
  have nd : ((report A H tiles t).map Prod.snd).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ once
    intro a b ma mb ne eq
    obtain ⟨u,_,e⟩ := (report_ok o I _).mp ma
    obtain ⟨w,_,f⟩ := (report_ok o I _).mp mb
    unfold value at e f
    apply ne
    exact Prod.ext (uniq _ u _ w (by grind)) eq
  refine ⟨nd,?_⟩
  rw [←List.length_map (f:=Prod.snd) (as:=report A H tiles t)]
  apply nd.length_le_of_subset
  intro v m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact ((report_ok o I _).mp mz).2.1
end Reports

#print axioms history
#print axioms report_ok
#print axioms route_ok
#print axioms route_size
end WordFredman
