import ParityRestore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The marked side contains more rows than columns in the original rectangle.
Find the crossing row of each cut by a finite scan of the matching. -/
namespace ParitySelect
open Lean.Grind ParityBR ParityRank ParityBridge ParityPeelPass ParityPeelMixed
  ParityInsertAug ParityInstall ParityAugment ParityNonzero ParityRestore
variable {V F K P R : Type} [Field F] [DecidableEq V] {G : Graph V} {f : ParityPD.Frame V}
  {A : R → V → F} {rs : List R} {M K₀ : V → V → F}
  {X Y Z H L D E B N B' N' U W : List V} {m : V → V} {support : V → V → Prop}
  {p q : Gate V} {xs ys : List (Gate V)}

theorem capacity (nd : X.Nodup) (ny : Y.Nodup)
    (into : ∀ i ∈ X, m i ∈ Y ∧ m (m i) = i) : X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons i X ih =>
    obtain ⟨hi,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,inv⟩ := into _ List.mem_cons_self
    have lt := ih rest (ny.erase (m i)) (by
      intro j hj
      obtain ⟨v,w⟩ := into _ (List.mem_cons_of_mem i hj)
      refine ⟨ny.mem_erase_iff.mpr ⟨?_,v⟩,w⟩
      intro eq
      have ne : j = i := w.symm.trans ((congrArg m eq).trans inv)
      exact hi (ne ▸ hj))
    have := List.length_erase_of_mem mem
    have := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

def bias (X Y : List V) (p : Gate V) :=
  (Y.filter p.mark).length < (X.filter p.mark).length

def source (X : List V) (m : V → V) (p : Gate V) :=
  (X.find? (fun i => p.mark i && !p.mark (m i))).getD p.row

theorem found (nd : (X++Y).Nodup) (pair : Pair M X Y m) (b : bias X Y p) :
    source X m p ∈ X ∧ p.mark (source X m p) = true ∧ p.mark (m (source X m p)) = false := by
  unfold source
  cases h : X.find? (fun i => p.mark i && !p.mark (m i)) with
  | none =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    apply False.elim
    apply Nat.not_le.mpr b
    apply capacity (m:=m) (List.filter_sublist.nodup l) (List.filter_sublist.nodup r)
    intro i hi
    obtain ⟨mem,mark⟩ := List.mem_filter.mp hi
    obtain ⟨v,w,_⟩ := pair.row _ mem
    have := List.find?_eq_none.mp h i mem
    exact ⟨List.mem_filter.mpr ⟨v,by simpa [mark] using this⟩,w⟩
  | some i =>
    exact ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

def lookup (ys : List (Gate V)) (x : V) := ys.find? (fun p => p.row == x)

theorem hit (ord : ys.Pairwise Before) (hp : p ∈ ys) : lookup ys p.row = some p := by
  unfold lookup
  induction ys with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hp with e|h
    · subst q; simp
    · have ne := Ne.symm (first _ h).row
      simp [ne,ih tail h]

def tags (X : List V) (m : V → V) (ys : List (Gate V)) : Tags V where
  src := fun x => ((lookup ys x).map (source X m)).getD x
  row := fun x => ((lookup ys x).map Gate.col).getD x
  mask := fun x => ((lookup ys x).map Gate.mark).getD (fun _ => false)

variable (s : ParityPeel.Labels B N B' N' D E U W (ys.map Gate.col) (ys.map Gate.row) H L Z)
  (d : Data M B B' D E U W (ys.map Gate.col) (ys.map Gate.row) xs ys)
  (orient : ∀ p ∈ ys, bias (L++U) (Z++W) p)
include s d orient
theorem schedule (pair : Pair M (L++U) (Z++W) m) :
    Schedule (L++U) (Z++W) m (tags (L++U) m ys) ys := by
  have ord := (List.pairwise_append.mp d.order).2.1
  have pp := List.nodup_append.mp (disjoint s)
  refine ⟨ord,?_,?_,?_,?_,?_,?_⟩
  · intro p h mem
    exact (List.nodup_append.mp pp.2.1).2.2 _ mem _ (d.new _ h).1 rfl
  · intro p h mem
    exact (List.nodup_append.mp pp.1).2.2 _ mem _ (d.new _ h).2 rfl
  · intro p h; simp [tags,hit ord h]
  · intro p h; simp [tags,hit ord h]
  · intro p h; simpa [tags,hit ord h] using (found (basic s) pair (orient p h)).1
  · intro p h; simpa [tags,hit ord h] using (found (basic s) pair (orient p h)).2

def finish (A : R → V → F) (rs : List R) (B B' N' D E U W L Z : List V)
    (M : V → V → F) (xs ys : List (Gate V)) (G : Graph V) :=
  ∃ m, Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧ Only M (L++U) (Z++W) m ∧
    let a := tags (L++U) m ys
    Schedule (L++U) (Z++W) m a ys ∧
    Success A rs B B' N' D E U W L Z (build a m M ys) a.row xs ys

variable (fresh : ∀ p ∈ ys, p.row ∉ N++(E++W))
    (rows : (xs.map Gate.row).Perm D) (cols : (xs.map Gate.col).Perm E)
    (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)
    [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (dual : ParityTight.Dual G support K P)
    (e : Realizes support M (L++U) (Z++W))
include fresh rows cols old rep dual e
theorem unique (u : Unique G (fun i => i ∈ (L++U)++(Z++W))) :
    finish A rs B B' N' D E U W L Z M xs ys G := by
  obtain ⟨m,mat,oo⟩ := forced dual e (basic s) u
  have sch := schedule s d orient oo.1
  exact ⟨m,mat,oo,sch,apply_copies s d oo sch fresh rows cols old rep⟩

theorem main (r : Route G f (L++U) (Z++W)) :
    finish A rs B B' N' D E U W L Z M xs ys G :=
  unique s d orient fresh rows cols old rep dual e (path r (basic s))

#print axioms capacity
#print axioms found
#print axioms hit
#print axioms schedule
#print axioms unique
#print axioms main
end ParitySelect
