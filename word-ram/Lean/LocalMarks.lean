import SinglePortExecution
/-! Concrete unit classification from a signed panel. Child membership
and bud incidence are read by a finite list search. -/
namespace LocalMarks
open Lean.Grind ParityBud RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildVirtual RebuildPartition RebuildStart RebuildChildren RebuildPrices

structure Scores where
  a : Nat → Int
  σ : Nat → Int

def empty : Scores := ⟨blank,blank⟩
def sign (w : World) (H : Nat) (d : Scores) (i : Nat) :=
  role w H (children w H) d.a d.σ i

def bounded (x : Int) := -1 ≤ x ∧ x ≤ 1
structure Marked (w : World) (H : Nat) (d : Scores) : Prop where
  bare : Bare w (children w H) d.a
  element : ∀ i, bounded (d.a i)
  node : ∀ k, bounded (d.σ k)

def atUnit (w : World) (i k : Nat) := w.S k i || decide (i = bud w k)
def lookup (w : World) (H i : Nat) := (children w H).find? (atUnit w i)

variable {w : World} {H i k j : Nat} {ks : List Nat} {σ : Nat → Int} {d : Scores}

theorem initial (w : World) (H : Nat) : Marked w H empty :=
  ⟨bare _ _,fun _ => by simp [bounded,empty,blank],fun _ => by simp [bounded,empty,blank]⟩

theorem uniqueAxis (l : Limbs w H ks) (hk : k ∈ ks)
    (hj : j ∈ ks) (e : bud w k = bud w j) : j = k :=
  owner (l.known hj) (l.known hk) (show slot w j (bud w k) from e.symm ▸ budSlot _ _) (budSlot _ _)

theorem ownCharge (w : World) (p : Prices Int) (σ : Nat → Int) (nd : ks.Nodup)
    (hk : k ∈ ks) (eq : ∀ j ∈ ks, bud w k = bud w j → j = k) :
    (kids w σ ks p).a (bud w k) = p.a (bud w k) + σ k := by
  induction ks generalizing p with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp nd
    rw [kids]
    rcases List.mem_cons.mp hk with rfl|m
    · have notBud : ∀ u ∈ js, bud w k ≠ bud w u :=
        fun u h e => off ((eq u (List.mem_cons_of_mem _ h) e) ▸ h)
      rw [kidsPrice _ _ notBud]
      simp [mark,bump]
    have ne : bud w k ≠ bud w j := fun e => off ((eq _ List.mem_cons_self e).symm ▸ m)
    rw [ih _ n m (fun _ h => eq _ (List.mem_cons_of_mem _ h))]
    simp [mark,bump,ne]

theorem signBud (l : Limbs w H (children w H)) (s : Marked w H d)
    (hk : k ∈ children w H) : sign w H d (bud w k) = -d.σ k := by
  have none : ∀ j ∈ children w H, w.S j (bud w k) ≠ true :=
    fun _ m e => Bool.false_ne_true ((budOutside l m hk).symm.trans e)
  rw [sign,role,outside _ none,trial,ownCharge _ _ _ l.nd hk (fun _ h => uniqueAxis l hk h)]
  simp [mark,bump,budNotTip l hk,s.bare.dummy _ (l.known hk) _ (budSlot w k)]

theorem locate (h : lookup w H i = some k) :
    k ∈ children w H ∧ (w.S k i = true ∨ i = bud w k) := by
  have t := List.find?_some h
  simp only [atUnit,Bool.or_eq_true,decide_eq_true_eq] at t
  exact ⟨List.mem_of_find?_eq_some h,t⟩

theorem uncovered (h : lookup w H i = none) :
    ∀ k ∈ children w H, w.S k i ≠ true ∧ i ≠ bud w k := by
  intro k hk
  have t := List.find?_eq_none.mp h k hk
  simp [atUnit] at t
  exact ⟨fun v => Bool.false_ne_true (t.1.symm.trans v),t.2⟩

theorem lone (l : Limbs w H (children w H)) (hi : i ∈ w.panel)
    (inside : w.S H i = true) (off : lookup w H i = none)
    (notTip : i ≠ tip w H) :
    i ∈ ends w.G := by
  rcases List.mem_append.mp hi with m|dummy
  · exact m
  obtain ⟨t,ht,u⟩ := ParityTight.ends_iff.mp dummy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  rcases dummyCover l hj u inside with e|⟨k,hk,b⟩|⟨k,hk,m⟩
  · exact False.elim (notTip e)
  · exact False.elim ((uncovered off _ hk).2 b)
  exact False.elim ((uncovered off _ hk).1 m)

theorem signLone (l : Limbs w H (children w H)) (d : Scores) (hi : i ∈ ends w.G)
    (off : lookup w H i = none) : sign w H d i = -d.a i := by
  rw [sign,role,trialReal l _ _ hi,outside _ (fun _ h => (uncovered off _ h).1)]
  omega

theorem signBound (l : Limbs w H (children w H)) (s : Marked w H d)
    (hi : i ∈ w.panel) (inside : w.S H i = true) : bounded (sign w H d i) := by
  cases e : lookup w H i with
  | some k =>
    obtain ⟨m,h|rfl⟩ := locate e
    · rw [sign,childRole l s.bare _ m hi h]
      exact s.node k
    rw [signBud l s m]
    have b := s.node k
    unfold bounded at *
    omega
  | none =>
    by_cases t : i = tip w H
    · subst i
      rw [sign,tipRole l s.bare]
      exact ⟨by decide,by decide⟩
    rw [signLone l _ (lone l hi inside e t) e]
    have b := s.element i
    unfold bounded at *
    omega

theorem unseen (l : Limbs w H (children w H)) (s : Marked w H d)
    (hi : i ∈ w.panel) (h : lookup w H i = some k) (idle : sign w H d i = 0) :
    d.σ k = 0 := by
  obtain ⟨m,t|rfl⟩ := locate h
  · rw [sign,childRole l s.bare _ m hi t] at idle
    exact idle
  rw [signBud l s m] at idle
  omega

theorem senderOut (l : Limbs w H (children w H)) (s : Marked w H d)
    (hi : i ∈ w.panel) (hk : k ∈ children w H) (idle : d.σ k = 0)
    (plus : sign w H d i = 1) : w.S k i = false ∧ i ≠ bud w k := by
  constructor
  · cases e : w.S k i
    · rfl
    rw [sign,childRole l s.bare _ hk hi e] at plus
    omega
  rintro rfl
  rw [signBud l s hk] at plus
  omega

#print axioms initial
#print axioms uniqueAxis
#print axioms ownCharge
#print axioms signBud
#print axioms locate
#print axioms uncovered
#print axioms lone
#print axioms signLone
#print axioms signBound
#print axioms unseen
#print axioms senderOut

end LocalMarks
