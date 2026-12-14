import SinglePortForestDriver
/-! Exact direct-unit classifier for the local forest. Selecting whole
units (not the root) produces a block closed under all old pairs and
all lower live cuts, including all inactive labels of these cuts. -/
namespace LocalUnits
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory RebuildProgram
  LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram

inductive UnitId where
  | root
  | node (k : Nat)
  | bare (n : Nat)
  deriving DecidableEq, Repr

def unitOf (w : World) (H i : Nat) :=
  if i = tip w H then UnitId.root else
    match lookup w H i with
    | some k => .node k
    | none => .bare (i/2)

def select (w : World) (H : Nat) (f : UnitId → Bool) (x : Nat) :=
  w.S H x && decide (x ≠ tip w H) && f (unitOf w H x)

structure Block (w : World) (H : Nat) (U : Nat → Bool) : Prop where
  inside : ∀ x, U x = true → w.S H x = true
  outside : U (tip w H) = false
  whole : ∀ e ∈ w.G, U e.1 = U e.2
  fixed : ∀ k ∈ children w H, ∀ x, w.S k x = true → U x = U (bud w k)

variable {w : World} {H i j k x y : Nat} {f : UnitId → Bool} {U : Nat → Bool}
  {F P : Type} [Field F] [IntModule P] [LE P] [LT P] {s : State F P}
  {rs : List Nat} {d : Scores}

theorem keyFound (l : Limbs w H (children w H)) (hk : k ∈ children w H)
    (atK : w.S k x = true ∨ x = bud w k) : lookup w H x = some k := by
  cases eq : lookup w H x with
  | none =>
    obtain ⟨h,b⟩ := uncovered eq _ hk
    exact False.elim (atK.elim h b)
  | some j =>
    obtain ⟨m,t⟩ := locate eq
    have same : j = k := by
      rcases t with a|rfl <;> rcases atK with b|e
      · exact l.disjoint _ m _ hk _ a b
      · exact False.elim ((noSlots l m a).2 _ hk e)
      · exact False.elim ((noSlots l hk b).2 _ m rfl)
      exact uniqueAxis l hk m e.symm
    rw [same]

theorem keyUnit (l : Limbs w H (children w H)) (hk : k ∈ children w H)
    (atK : w.S k x = true ∨ x = bud w k) : unitOf w H x = .node k := by
  have away : x ≠ tip w H := by
    rcases atK with h|rfl
    · exact (noSlots l hk h).1
    exact budNotTip l hk
  simp [unitOf,away,keyFound l hk atK]

theorem away (m : x ∈ ends w.G) (hk : k ∈ w.keys) (a : slot w k i) : x ≠ i :=
  (List.nodup_append.mp w.labels).2.2 _ m _ (slotEnd hk a)

theorem realSame (n : Numbered w) (l : Limbs w H (children w H))
    {e : Nat × Nat} (he : e ∈ w.G) : unitOf w H e.1 = unitOf w H e.2 := by
  have a : e.1 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inl rfl⟩
  have b : e.2 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inr rfl⟩
  have eq : lookup w H e.1 = lookup w H e.2 := by
    cases o : lookup w H e.1 with
    | some k =>
      obtain ⟨h,t⟩ := locate o
      have inside := t.resolve_right (away a (l.known h) (budSlot w k))
      exact (keyFound l h (.inl ((w.real _ (l.known h) _ he).symm.trans inside))).symm
    | none =>
      cases p : lookup w H e.2 with
      | none => rfl
      | some k =>
        obtain ⟨h,t⟩ := locate p
        have inside := t.resolve_right (away b (l.known h) (budSlot w k))
        exact False.elim ((uncovered o _ h).1 ((w.real _ (l.known h) _ he).trans inside))
  have div : e.1 / 2 = e.2 / 2 := by
    obtain ⟨k,rfl⟩ := n e he
    simp only [pair]; omega
  rw [unitOf,unitOf,ite_eq_right (away a l.root (tipSlot w H)),
    ite_eq_right (away b l.root (tipSlot w H)),eq,div]

theorem selected (n : Numbered w) (l : Limbs w H (children w H)) (f : UnitId → Bool) :
    Block w H (select w H f) := by
  refine ⟨fun x h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,?_,?_,?_⟩
  · simp [select]
  · intro e he
    have a : e.1 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inl rfl⟩
    have b : e.2 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inr rfl⟩
    simp [select,w.real _ l.root _ he,away a l.root (tipSlot w H),away b l.root (tipSlot w H),
      realSame n l he]
  intro k hk x h
  have right := slotInside (l.known hk) l.root (l.proper _ hk).1 (l.proper _ hk).2 (budSlot w k)
  simp [select,(l.proper _ hk).2 _ h,right,(noSlots l hk h).1,budNotTip l hk,
    keyUnit l hk (Or.inl h),keyUnit l hk (Or.inr rfl)]

theorem intact (l : Limbs w H (children w H)) (b : Block w H U) (hj : j ∈ w.keys)
    (a : slot w j x) (c : slot w j y) : U x = U y := by
  have one (x y : Nat) (a : slot w j x) (c : slot w j y) (p : U x = true) : U y = true := by
    have inside := b.inside _ p
    rcases dummyCover l hj a inside with e|⟨k,hk,e⟩|⟨k,hk,m⟩
    · exact False.elim (Bool.false_ne_true (b.outside.symm.trans (e ▸ p)))
    · subst x
      have same := owner hj (l.known hk) a (budSlot w k)
      subst j
      rcases splitSlot (l.known hk) c with rfl|rfl
      · exact (b.fixed _ hk _ (sides (l.known hk)).1).trans p
      exact p
    by_cases h : j = k
    · subst j
      rcases splitSlot (l.known hk) c with rfl|rfl
      · exact (b.fixed _ hk _ (sides (l.known hk)).1).trans ((b.fixed _ hk _ m).symm.trans p)
      exact (b.fixed _ hk _ m).symm.trans p
    have my := (sameSide (l.known hk) hj (Ne.symm h) c a).trans m
    exact (b.fixed _ hk _ my).trans ((b.fixed _ hk _ m).symm.trans p)
  have first := one x y a c
  have second := one y x c a
  cases hx : U x <;> cases hy : U y <;> grind

theorem nonempty (l : Limbs w H (children w H)) (b : Block w H U)
    (h : x ∈ w.panel) (u : U x = true) : ∃ i ∈ ends w.G, U i = true := by
  cases p : lookup w H x with
  | none =>
    have ne : x ≠ tip w H := fun e => Bool.false_ne_true (b.outside.symm.trans (e ▸ u))
    exact ⟨x,lone l h (b.inside _ u) p ne,u⟩
  | some k =>
    obtain ⟨m,a⟩ := locate p
    obtain ⟨i,r,t⟩ := l.inhabited _ m
    refine ⟨i,r,(b.fixed _ m _ t).trans ?_⟩
    rcases a with h|rfl
    · exact (b.fixed _ m _ h).symm.trans u
    exact u

#print axioms keyFound
#print axioms keyUnit
#print axioms away
#print axioms realSame
#print axioms selected
#print axioms intact
#print axioms nonempty

end LocalUnits
