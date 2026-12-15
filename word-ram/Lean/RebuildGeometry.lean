import ParityInvariantCarry
/-!
# A waiting-parent footprint on actual labels
The witness whose minor is taken is vs; its missing endpoint is v.
No parity counts are fields of Footprint. They are derived for
*each* lower cut from actual real pairs and dummy names.
-/
namespace RebuildGeometry
open Lean.Grind ParityBud ParityOptimal ParityLayout ParityConnectGate
  ParityProgressShape ParityShieldTerm

structure World where
  G : Pairs Nat
  S : Nat → Nat → Bool
  keys : List Nat
  t : Nat → Nat × Nat
  unique : keys.Nodup
  labels : (ends G ++ ends (keys.map t)).Nodup
  real : ∀ k ∈ keys, ∀ e ∈ G, S k e.1 = S k e.2
  own : ∀ k ∈ keys, ∀ j ∈ keys, S k (t j).1 ≠ S k (t j).2 ↔ k = j

def World.panel (w : World) := ends w.G ++ ends (w.keys.map w.t)
def slot (w : World) (k x : Nat) := x = (w.t k).1 ∨ x = (w.t k).2

structure Footprint (w : World) (H v : Nat) (vs : List Nat) : Prop where
  parent : H ∈ w.keys
  vertex : v ∈ ends w.G
  nd : (v::vs).Nodup
  panel : vs ⊆ w.panel
  inside : ∀ i ∈ v::vs, w.S H i = true
  complete : ∀ e ∈ w.G, e.1 ∈ v::vs ↔ e.2 ∈ v::vs
  stored : ∀ k ∈ w.keys, ∀ i, slot w k i → (i ∈ vs ↔ w.S H i = true)

variable {w : World} {H v k i : Nat} {vs : List Nat}

theorem popFilter (s f : Nat → Bool) (xs : List Nat) :
    pop s (xs.filter f) = pop (fun i => s i && f i) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases g : f x <;> simp [pop,g,ih]

theorem slotEnd (hk : k ∈ w.keys) (hi : slot w k i) :
    i ∈ ends (w.keys.map w.t) :=
  ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem hk,hi⟩

variable (f : Footprint w H v vs)
include f

theorem filterPanel : (v::vs).Perm (w.panel.filter (fun x => decide (x ∈ v::vs))) := by
  apply ParityInvariantTriangle.equal f.nd (List.filter_sublist.nodup w.labels)
  intro i
  have inside : i ∈ v::vs → i ∈ w.panel := by
    rintro t
    rcases List.mem_cons.mp t with rfl|t
    · exact List.mem_append_left _ f.vertex
    exact f.panel t
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨inside h,h⟩,And.right⟩

theorem noDummy (hk : k ∈ w.keys) (hi : slot w k i) : i ≠ v :=
  fun e => (List.nodup_append.mp w.labels).2.2 v f.vertex i (slotEnd hk hi) e.symm

theorem odd (hk : k ∈ w.keys) (low : Below w.S k H) :
    pop (w.S k) (v::vs) % 2 = 1 := by
  let s := fun i => w.S k i && decide (i ∈ v::vs)
  have realZero : crosses s w.G = 0 := by
    apply no_cross
    intro e he
    unfold s
    simp only [w.real _ hk _ he, f.complete _ he]
  have exactD (j : Nat) (hj : j ∈ w.keys) (i : Nat) (hi : slot w j i) :
      s i = w.S k i := by
    unfold s
    cases c : w.S k i
    · rfl
    have mem := (f.stored _ hj _ hi).mpr (low _ c)
    simp [mem]
  have dummyOne : crosses s (w.keys.map w.t) = 1 := by
    apply own_dummy _ _ _ _ w.unique hk
    intro j hj
    rw [exactD j hj _ (.inl rfl),exactD j hj _ (.inr rfl)]
    exact w.own k hk j hj
  rw [pop_perm _ (filterPanel f),popFilter,World.panel,pop_append]
  change (pop s (ends w.G) + pop s (ends (w.keys.map w.t))) % 2 = 1
  have r := crossing_parity s w.G
  have d := crossing_parity s (w.keys.map w.t)
  omega

theorem parity (hk : k ∈ w.keys) (low : Below w.S k H) :
    pop (w.S k) vs % 2 = (!w.S k v).toNat := by
  have e := odd f hk low
  rw [pop] at e
  cases h : w.S k v <;> simp [h] at e ⊢ <;> omega

theorem even : vs.length % 2 = 0 := by
  have r := parity f f.parent (fun _ h => h)
  have n := ParityConnectJoin.insideCount vs (s:=w.S H)
    (fun _ h => f.inside _ (List.mem_cons_of_mem _ h))
  simpa [n,f.inside v List.mem_cons_self] using r

theorem nonDescendant (lam : (Below w.S k H ∨ Below w.S H k ∨
      ∀ x, w.S k x = true → w.S H x = false))
    (outside : ¬ (k ≠ H ∧ Below w.S k H)) : pop (w.S k) vs % 2 = 0 := by
  have all (sub : Below w.S H k) : pop (w.S k) vs % 2 = 0 := by
    rw [ParityConnectJoin.insideCount vs (s:=w.S k) (fun _ h =>
      sub _ (f.inside _ (List.mem_cons_of_mem _ h)))]
    exact even f
  rcases lam with below|above|apart
  · have eq : k = H := Classical.byContradiction fun n => outside ⟨n,below⟩
    subst k
    exact all (fun _ h => h)
  · exact all above
  · have none : pop (w.S k) vs = 0 := by
      apply (ParityTight.zero _).mpr
      intro i hi inside
      have t := f.inside i (List.mem_cons_of_mem _ hi)
      have u := apart i inside
      rw [t] at u; contradiction
    rw [none]

/-- Obtain both slots of a true descendant, using only its own split. -/
theorem both (hk : k ∈ w.keys) (ne : k ≠ H) (low : Below w.S k H) :
    w.S H (w.t k).1 = true ∧ w.S H (w.t k).2 = true := by
  have own := (w.own _ hk _ hk).mpr rfl
  have same : w.S H (w.t k).1 = w.S H (w.t k).2 :=
    Classical.byContradiction fun e => ne ((w.own _ f.parent _ hk).mp e).symm
  have l := low (w.t k).1
  have r := low (w.t k).2
  cases h₁ : w.S k (w.t k).1 <;> cases h₂ : w.S k (w.t k).2 <;> grind

def localKeys (w : World) (cs : List Nat) (H : Nat) :=
  cs.filter (fun k => decide (k ∈ w.keys) && w.S H (w.t k).1 && w.S H (w.t k).2)

variable {P : Type} [IntModule P] {q : Nat → P} {cs : List Nat}

theorem floorLocal (lam : ∀ k ∈ cs, Below w.S k H ∨ Below w.S H k ∨
      ∀ x, w.S k x = true → w.S H x = false)
    (covered : ∀ k ∈ cs, q k ≠ 0 → k ≠ H → Below w.S k H → k ∈ w.keys) :
    floorCost w.S q (localKeys w cs H) vs = floorCost w.S q cs vs := by
  induction cs with
  | nil => rfl
  | cons k rest ih =>
    have tail := ih (fun _ h => lam _ (List.mem_cons_of_mem _ h))
      (fun _ h => covered _ (List.mem_cons_of_mem _ h))
    unfold localKeys at *
    rw [List.filter_cons,floorCost]
    split
    · rw [floorCost,tail]
    · rename_i off
      rw [tail]
      by_cases zero : q k = 0
      · rw [zero,ParityTight.copies_zero]; grind
      have notLower : ¬(k ≠ H ∧ Below w.S k H) := by
        rintro ⟨n,low⟩
        have m := covered _ List.mem_cons_self zero n low
        obtain ⟨l,r⟩ := both f m n low
        exact off (by simp [m,l,r])
      rw [nonDescendant f (lam _ List.mem_cons_self) notLower,copies]
      grind

theorem gapLocal (a : Nat → P) (lam : ∀ k ∈ cs, Below w.S k H ∨ Below w.S H k ∨
      ∀ x, w.S k x = true → w.S H x = false)
    (covered : ∀ k ∈ cs, q k ≠ 0 → k ≠ H → Below w.S k H → k ∈ w.keys) :
    gap w.S (localKeys w cs H) a q vs = gap w.S cs a q vs := by
  rw [gap,gap,floorLocal f lam covered]

#print axioms popFilter
#print axioms slotEnd
#print axioms filterPanel
#print axioms noDummy
#print axioms odd
#print axioms parity
#print axioms even
#print axioms nonDescendant
#print axioms both
#print axioms floorLocal
#print axioms gapLocal
end RebuildGeometry
