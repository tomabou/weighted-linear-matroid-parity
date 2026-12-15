import ParityForecast

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Price digits, cuts of the current path, and per-anchor forecasts.

An old ancestor path is listed from the anchor outward. Its current version
is cut into the part below the unit under inspection, the unit itself, and
the path above. Old units are identified by their logical names; new units
are opened to their leaves. A line belonging to an intact unit is private
to it. Prefix price equations concern the SAME surviving sender. No bound on
its distance in the old list is assumed.

The geometric hypotheses in Cut describe individual path occurrences. They
do not construct paths from a matrix. In particular, deriving the membership
and height rules of Cut from a particular blossom search remains separate.
-/
namespace ParityRoute
open ParityForecast Lean.Grind
variable {L E I P R : Type}

/-- Doubled perturbation coefficients. Sources can use ±1 and ordinary
lines ±2. Comparisons after a change of root involve a difference. -/
def code (f : L → Int) : List L → Int
  | [] => 0
  | l::ls => f l + 32 * code f ls

def small (f : L → Int) : Prop := ∀ l, -2 ≤ f l ∧ f l ≤ 2

theorem recover {f g a b : L → Int}
    (hf : small f) (hg : small g) (ha : small a) (hb : small b)
    (ls : List L) (h : code f ls - code g ls = code a ls - code b ls)
    (i : L) (hi : i ∈ ls) : f i - g i = a i - b i := by
  induction ls with
  | nil => simp at hi
  | cons j js ih =>
    rw [code,code,code,code] at h
    have := hf j
    have := hg j
    have := ha j
    have := hb j
    rcases List.mem_cons.mp hi with eq | ht
    · subst i; omega
    · exact ih (by omega) ht

/-- For an old token use its two sender paths to the same old original
vertex as reference. A zero external shift also permits zero reference
paths. A nonzero shift need not admit any global cancellation as a price. -/
def Ref (ls : List L) (δ : Int) (i : L) :=
  ∃ a b : L → Int, small a ∧ small b ∧
    code a ls - code b ls = δ ∧ a i = b i

theorem same_digit {ls : List L} {δ : Int} {i : L} (hi : i ∈ ls)
    {f g : L → Int} (hf : small f) (hg : small g)
    (h : code f ls - code g ls = δ) (ref : Ref ls δ i) :
    f i = g i := by
  obtain ⟨a,b,ha,hb,hc,hz⟩ := ref
  have := recover hf hg ha hb ls (h.trans hc.symm) i hi
  omega

theorem zero_shift (ls : List L) (i : L) : Ref ls 0 i :=
  ⟨fun _ => 0,fun _ => 0,fun _ => by simp,fun _ => by simp,
   by omega, rfl⟩

/-- Disjoint pieces of the real-pair support. An old source can be
represented by the signed digit of its own line. -/
structure Pieces (E L : Type) where
  hit : E → L → Bool
  sign : L → Int
  bounds : small sign
  nonzero : ∀ i, sign i ≠ 0

def digits (p : Pieces E L) (xs : List E) (i : L) :=
  if xs.any (fun j => p.hit j i) then p.sign i else (0 : Int)

theorem small_digits (p : Pieces E L) (xs : List E) : small (digits p xs) := by
  intro i
  unfold digits
  split
  · exact p.bounds i
  · decide

theorem membership (p : Pieces E L) (xs : List E) (i : L) :
    digits p xs i ≠ 0 ↔ ∃ j ∈ xs, p.hit j i = true := by
  unfold digits
  rw [←List.any_eq_true]
  split
  · exact iff_of_true (p.nonzero _) (by assumption)
  · simp_all

/-- Old support fragments of the complete path to a surviving anchor
outlet. The extra leaf covers the part inside the anchor. The current
lower part can be nonempty, e.g. the leaves of its new containing block
when we are asking for the sender in the preceding block. -/
structure Cut (chain ledger : List E) (L : Type) where
  ls : List L
  tag : E → L
  old : Pieces E L
  cur : Pieces E L
  inside : E
  upper : List E
  body : List E
  lower : List E
  delta : Int
  available : ∀ e ∈ chain, tag e ∈ ls
  own : ∀ e ∈ chain, old.hit e (tag e) = true
  ref : ∀ e ∈ chain, Ref ls delta (tag e)
  full : code (digits cur (lower ++ body ++ upper)) ls -
         code (digits old (inside::chain)) ls = delta
  -- Unpaid old units cannot be split. A marker of an old unit that
  -- occurs intact in the unit under inspection cannot be used upstream.
  private_unpaid : ∀ f ∈ chain, f ∉ ledger → ∀ z ∈ lower ++ body ++ upper,
    cur.hit z (tag f) = true → z = f
  private_body : ∀ e ∈ chain, e ∈ body → ∀ z ∈ upper, cur.hit z (tag e) = false
  -- An unpaid old unit is still maximal; it cannot be folded into the
  -- anchored unit below the queried sender or merged with a sibling.
  below : ∀ f ∈ chain, f ∈ lower → f ∈ ledger
  solitary : ∀ f ∈ chain, f ∉ ledger → f ∈ body → body = [f]
  -- Price of an unchanged old sender, with the same root shift as full.
  sender : ∀ f ∈ chain, f ∉ ledger →
    ∀ a b c d, chain = a ++ f::b → upper = c ++ f::d →
      code (digits cur (f::d)) ls - code (digits old (f::b)) ls = delta

variable {chain ledger : List E}

/-- Unchanged units cannot vanish from the path, even if another part of
the forest has been rearranged or the old local root no longer exists. -/
theorem occurs (p : Cut chain ledger L) {f : E} (hf : f ∈ chain)
    (hu : f ∉ ledger) : f ∈ p.body ∨ f ∈ p.upper := by
  have eq := same_digit (p.available f hf) (small_digits _ _) (small_digits _ _)
    p.full (p.ref f hf)
  have old : digits p.old (p.inside::chain) (p.tag f) ≠ 0 :=
    (membership _ _ _).mpr ⟨f,List.mem_cons_of_mem _ hf,p.own f hf⟩
  rw [←eq] at old
  obtain ⟨z,hz,huse⟩ := (membership _ _ _).mp old
  have own := p.private_unpaid f hf hu z hz huse
  subst z
  simp only [List.mem_append] at hz
  exact hz.elim (fun h => Or.inl (h.resolve_left (fun hl => hu (p.below f hf hl)))) Or.inr

/-- Every nearer old ancestor is already paid if an old leaf e is used
by the unit at the cut. This derives the premise of Forecast.frontier. -/
theorem nearer_paid (p : Cut chain ledger L) {e : E} {xs ys : List E}
    (split : chain = xs ++ e::ys) (hd : chain.Nodup) (he : e ∈ p.body) :
    ∀ f ∈ xs, f ∈ ledger := by
  intro f hf
  have olde : e ∈ chain := by rw [split]; simp
  have oldf : f ∈ chain := by rw [split]; simp [hf]
  have ne : e ≠ f := by
    rw [split] at hd
    exact Ne.symm ((List.nodup_append.mp hd).2.2 f hf e List.mem_cons_self)
  apply Classical.byContradiction
  intro hu
  rcases occurs p oldf hu with inbody|up
  · rw [p.solitary f oldf hu inbody,List.mem_singleton] at he
    exact ne he
  obtain ⟨a,b,ab⟩ := List.mem_iff_append.mp hf
  obtain ⟨c,d,cd⟩ := List.mem_iff_append.mp up
  have split' : chain = a ++ f::(b ++ e::ys) := by rw [split,ab]; simp
  have pr := p.sender f oldf hu a (b ++ e::ys) c d split' cd
  have eq := same_digit (p.available e olde) (small_digits _ _) (small_digits _ _)
    pr (p.ref e olde)
  have h1 : digits p.old (f::(b ++ e::ys)) (p.tag e) ≠ 0 :=
    (membership _ _ _).mpr ⟨e,by simp,p.own e olde⟩
  rw [←eq] at h1
  obtain ⟨z,hz,huse⟩ := (membership _ _ _).mp h1
  have upz : z ∈ p.upper := by rw [cd]; exact List.mem_append.mpr (.inr hz)
  rw [p.private_body e olde he z upz] at huse
  contradiction

variable [DecidableEq E]
theorem rank (p : Cut chain ledger L) (hd : chain.Nodup)
    {k : Nat} (hk : ledger.length ≤ k) {e : E} (ho : e ∈ chain)
    (he : e ∈ p.body) : e ∈ chain.take (k+1) := by
  obtain ⟨xs,ys,h⟩ := List.mem_iff_append.mp ho
  have hpay := nearer_paid p h hd he
  rw [h] at hd ⊢
  exact frontier (List.nodup_append.mp hd).1 hpay hk

/-- The maps are local to one anchor. Events, in contrast, are charged by
a global name shared across anchors. A cancelled hidden event can carry
no payload. -/
structure Plan (E I : Type) where
  ancestors : List E
  events : List E
  original : E → List I
  emerging : E → List I
  distinct : ancestors.Nodup
  maxOrig : ∀ e, (original e).length ≤ 2
  maxNew : ∀ e, (emerging e).length ≤ 3

def prepare (a : Plan E I) (k : Nat) :=
  (a.ancestors.take (k+1)).flatMap a.original ++ (a.events.take k).flatMap a.emerging

def panelOf (plans : List (Plan E I)) (free : List I) (k : Nat) :=
  free ++ plans.flatMap (fun a => prepare a k)

omit [DecidableEq E] in
theorem panel_bound (plans : List (Plan E I)) (free : List I) (k : Nat) :
    (panelOf plans free k).length ≤ free.length + plans.length * (5*k+2) := by
  rw [panelOf,List.length_append]
  apply Nat.add_le_add_left
  apply pack_bound
  intro a
  rw [prepare,List.length_append]
  have h₀ := pack_bound _ (a.ancestors.take (k+1)) _ a.maxOrig
  have h₁ := pack_bound _ (a.events.take k) _ a.maxNew
  rw [List.length_take] at h₀ h₁
  omega

section Times
variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P]
variable {start now : P} {prices : E → List P} {plans : List (Plan E I)}
  {free : List I}

structure Ready (plans : List (Plan E I)) (start now : P)
    (prices : E → List P) (ledger : List E) : Prop where
  distinct : ∀ a ∈ plans, a.events.Nodup
  sorted : ∀ a ∈ plans, a.events.Pairwise
    (fun e f => start + (prices e).sum ≤ start + (prices f).sum)
  payment : ∀ a ∈ plans, ∀ e ∈ a.events, Accounted start now prices ledger e

/-- The three kinds of actual leaf addresses, before truncation. A paid
cancellation alone never proves that a hidden child has been exposed. -/
inductive Leaf (L : Type) (plans : List (Plan E I)) (free : List I)
    (ledger : List E) (start now : P) (prices : E → List P) : I → Prop where
  | base (i : I) (hi : i ∈ free) : Leaf L plans free ledger start now prices i
  | old (a : Plan E I) (ha : a ∈ plans) (p : Cut a.ancestors ledger L)
      (e : E) (he : e ∈ a.ancestors) (hb : e ∈ p.body) (i : I)
      (hi : i ∈ a.original e) : Leaf L plans free ledger start now prices i
  | exposed (a : Plan E I) (ha : a ∈ plans) (e : E) (he : e ∈ a.events)
      (t : P) (ht : t ≤ now) (hd : Drain start (prices e) t []) (i : I)
      (hi : i ∈ a.emerging e) : Leaf L plans free ledger start now prices i

theorem leaf_mem {k : Nat} (hk : ledger.length ≤ k)
    (hr : Ready plans start now prices ledger)
    (i : I) (h : Leaf L plans free ledger start now prices i) :
    i ∈ panelOf plans free k := by
  unfold panelOf
  cases h with
  | base _ hi => exact List.mem_append.mpr (.inl hi)
  | old a ha p e he hb _ hi =>
    have he' := rank p a.distinct hk he hb
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,ha,
      List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨e,he',hi⟩))⟩))
  | exposed a ha e he t ht hd _ hi =>
    have hc := clock_covered (hr.distinct a ha) (hr.sorted a ha) (hr.payment a ha)
    have he' := due_in_prefix hc hk he (by
      change start + (prices e).sum ≤ now
      rw [exposure_time hd]
      exact ht)
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,ha,
      List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,he',hi⟩))⟩))

end Times

/-- A proof for a single target need only supply ONE entrance, and different
proofs for the same operation can use different entrances. No proof is used
to change the forward operation. -/
inductive Need [Zero R] (leaf : I → Prop) : List (Op I R) → I → Prop where
  | seed (i : I) (hi : leaf i) : Need leaf [] i
  | keep {ops : List (Op I R)} {i : I} (h : Need leaf ops i)
      (op : Op I R) (ne : i ≠ dest op) : Need leaf (ops ++ [op]) i
  | left {ops : List (Op I R)} {a : I} (h : Need leaf ops a)
      (out b : I) (w : Bool) : Need leaf (ops ++ [.pivot out a b w]) out
  | right {ops : List (Op I R)} {b : I} (h : Need leaf ops b)
      (out a : I) (w : Bool) : Need leaf (ops ++ [.pivot out a b w]) out
  | shear {ops : List (Op I R)} {t : I} (h : Need leaf ops t)
      (d : I) (c : R) (hd : c ≠ 0 → Need leaf ops d) :
      Need leaf (ops ++ [.shear t d c]) t

section Batches
variable [Zero R] {ops : List (Op I R)} {leaf : I → Prop} {y d a b : I}

def updates (d : I) (xs : List (I × R)) : List (Op I R) :=
  xs.map fun (j,c) => .shear j d c

/-- No condition on the number, order, or previous status of the *other*
updated rows. Applicable to exposure, graft, and partial corrections. -/
theorem preserve (hd : Need leaf ops d) (hy : Need leaf ops y)
    (xs : List (I × R)) : Need leaf (ops ++ updates d xs) y := by
  induction xs generalizing ops with
  | nil => simpa [updates]
  | cons s xs ih =>
    obtain ⟨t,c⟩ := s
    have all : ∀ i, Need leaf ops i → Need leaf (ops ++ [.shear t d c]) i := by
      intro i hi
      by_cases he : i = t
      · subst i
        exact .shear hi d c (fun _ => hd)
      · exact .keep hi _ he
    simpa [updates] using ih (all _ hd) (all _ hy)

/-- A single provable entrance suffices for the new bud and *all*
provable old endpoints. The proof does not choose the actual pivot. -/
theorem merge_batch (h : Need leaf ops a ∨ Need leaf ops b)
    (out : I) (w : Bool) (xs : List (I × R)) (hy : y = out ∨ Need leaf ops y) :
    Need leaf (ops ++ [.pivot out a b w] ++ updates out xs) y := by
  have bud : Need leaf (ops ++ [.pivot out a b w]) out :=
    h.elim (fun h => .left h out b w) (fun h => .right h out a w)
  refine preserve bud ?_ _
  by_cases he : y = out
  · exact he.symm ▸ bud
  · exact .keep (hy.resolve_left he) _ he

end Batches

section Execution
variable [DecidableEq I] [CommRing R] [DecidableEq R]
variable {ps : List I} {ops : List (Op I R)} {leaf : I → Prop}

theorem always_safe (hs : Safe ps s) (ops : List (Op I R)) :
    Safe ps (ops.foldl step s) := by
  induction ops generalizing s with
  | nil => exact hs
  | cons op tail ih => exact ih (step_safe hs op)

theorem need_marked (hm : ∀ i, leaf i → i ∈ ps)
    {y : I} (h : Need leaf ops y) :
    ((ops.foldl step (initial ps)) y).flag = true := by
  induction h with
  | seed i hi => exact decide_eq_true (hm _ hi)
  | keep _ op ne ih => simpa [step,ne] using ih
  | left _ out b w ih => simp [step,dest,value,choose,ih]
  | @right ops b _ out a w ih =>
    by_cases ha : ((ops.foldl step (initial ps)) a).flag = true <;>
      simp [step,dest,value,choose,ha,ih]
  | shear _ d c _ ih id =>
    by_cases hc : c = 0
    · simp [step,dest,value,combine,hc,ih]
    · simp [step,dest,value,combine,hc,ih,id hc]

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P]

/-- One common panel suffices for simultaneous targets even if two proofs
of supporting the same bud pull different branches of the same pivot. -/
theorem route_forecast {start now : P} {prices : E → List P}
    {plans : List (Plan E I)} {free ys : List I} {k : Nat}
    (hk : ledger.length ≤ k) (hr : Ready plans start now prices ledger)
    (hn : ∀ y ∈ ys, Need (Leaf L plans free ledger start now prices) ops y) :
    let ps := panelOf plans free k
    ps.length ≤ free.length + plans.length * (5*k+2) ∧
    ∀ y ∈ ys, Good ps ((ops.foldl step (initial ps)) y) := by
  exact ⟨panel_bound _ _ _,fun y hy => always_safe (initial_safe _) ops y
    (need_marked (leaf_mem hk hr) (hn y hy))⟩

end Execution

#print axioms recover
#print axioms same_digit
#print axioms zero_shift
#print axioms small_digits
#print axioms membership
#print axioms occurs
#print axioms nearer_paid
#print axioms rank
#print axioms panel_bound
#print axioms leaf_mem
#print axioms preserve
#print axioms merge_batch
#print axioms always_safe
#print axioms need_marked
#print axioms route_forecast
end ParityRoute
