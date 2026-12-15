import RebuildGateGeometry
/-! All old normalized slots stay normalized across a Graft and an
elimination, including waiting ancestors. The guard for the operated
slot itself is proved on the actual masked update. -/
namespace RebuildGateMove
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildChildren RebuildBorderShape
  RebuildGraft RebuildGraftDual RebuildRetire RebuildGateGeometry

variable {F P : Type} [Field F] {M : Nat → Nat → F} {s : State F P}
  {w : World} {k i j r x y : Nat}

def NoLoop (M : Nat → Nat → F) := ∀ x, M x x = 0

theorem turn (h : GateRule w M k) :
    (∀ x y, Touch (ParityProjection.turn M) x y → slot w k x →
      w.S k x = w.S k y ∨ slot w k y) :=
  fun _ _ e m => h.2 _ _ e.symm m

theorem mateSide (_hk : k ∈ w.keys) (g : GateRule w M k) {b : Bool}
    (slotX : slot w k x) (a : w.S k x = b) (e : Touch M x y) : Side w k b y :=
  (g.2 _ _ e slotX).imp_left (fun t => t.symm.trans a)

theorem graftEffect (hk : k ∈ s.w.keys) (g : GateRule s.w s.M k)
    (nl : NoLoop s.M) (out : s.w.S k r = false) (enter : Touch s.M r (bud s.w k))
    (diff : (graft s k r).M i j ≠ s.M i j) :
    (Impulse s.w k s.M i j ∨ Impulse s.w k s.M j i) ∧ i ≠ j ∧
    (slot s.w k i ∨ slot s.w k j → s.w.S k i = true ∧ s.w.S k j = true) := by
  have raw :
      (s.w.S k j = true ∧ Touch s.M i (bud s.w k) ∧ Touch s.M j r) ∨
      (s.w.S k i = true ∧ Touch s.M j (bud s.w k) ∧ Touch s.M i r) := by
    simp only [graft] at diff
    split at diff
    · rw [repair] at diff
      split at diff
      · obtain ⟨a,b⟩ := changed diff
        exact .inl ⟨by assumption,.inl a,.inr b⟩
      exact False.elim (diff rfl)
    change repair (ParityProjection.turn s.M) r (bud s.w k) (s.w.S k) j i ≠
      ParityProjection.turn s.M j i at diff
    rw [repair] at diff
    split at diff
    · obtain ⟨a,b⟩ := changed diff
      exact .inr ⟨by assumption,.inr a,.inl b⟩
    exact False.elim (diff rfl)
  have clip (x y) (inside : s.w.S k y = true) (a : Touch s.M x (bud s.w k))
      (b : Touch s.M y r) : Impulse s.w k s.M x y ∧ x ≠ y ∧
      (slot s.w k x ∨ slot s.w k y → s.w.S k x = true ∧ s.w.S k y = true) := by
    have ns (t u) (live : Touch s.M t u) : t ≠ u := by
      rintro rfl
      exact live.elim (fun m => m (nl t)) (fun m => m (nl t))
    have donor := mateSide hk g (budSlot _ _) (sides hk).2 a.symm
    have notSlotY : ¬slot s.w k y := by
      intro sy
      have sr := (g.2 _ _ b sy).resolve_left (by rw [inside,out]; decide)
      rcases splitSlot hk sr with e|e
      · exact Bool.false_ne_true (out.symm.trans (e.symm ▸ (sides hk).1))
      exact ns _ _ enter e
    have ne : x ≠ y := by
      rintro rfl
      exact Bool.false_ne_true ((donor.resolve_right notSlotY).symm.trans inside)
    refine ⟨⟨donor,.inl inside,.inr ⟨_,.inr (budSlot _ _),a⟩,.inr ⟨_,.inl out,b⟩⟩,ne,?_⟩
    intro m
    rcases splitSlot hk (m.resolve_right notSlotY) with e|e
    · exact ⟨e.symm ▸ (sides hk).1,inside⟩
    exact False.elim (ns _ _ a e)
  rcases raw with ⟨d,a,b⟩|⟨d,a,b⟩
  · obtain ⟨l,m,n⟩ := clip _ _ d a b
    exact ⟨.inl l,m,n⟩
  obtain ⟨l,m,n⟩ := clip _ _ d a b
  exact ⟨.inr l,Ne.symm m,fun t => (n t.symm).symm⟩

theorem graftGuards (lam : Laminar s.w.S s.w.keys) (hk : k ∈ s.w.keys)
    (g : Guards s) (nl : NoLoop s.M) (out : s.w.S k r = false)
    (enter : Touch s.M r (bud s.w k)) :
    Guards (graft s k r) ∧ NoLoop (graft s k r).M := by
  have info := fun i j e => graftEffect hk (g _ hk) nl out enter (i:=i) (j:=j) e
  constructor
  · intro J hj
    change GateRule s.w (graft s k r).M J
    by_cases eq : J = k
    · subst J
      have same : (graft s k r).M (s.w.t k).1 (s.w.t k).2 =
          s.M (s.w.t k).1 (s.w.t k).2 := by
        apply Classical.byContradiction
        intro e
        obtain ⟨a,b⟩ := (info _ _ e).2.2 (.inl (.inl rfl))
        exact (s.w.own k hk k hk).mpr rfl (a.trans b.symm)
      refine ⟨same ▸ (g _ hk).1,?_⟩
      intro i j nz m
      rcases nz with h|h
      · by_cases d : (graft s k r).M i j = s.M i j
        · exact (g _ hk).2 _ _ (.inl (d ▸ h)) m
        obtain ⟨a,b⟩ := (info _ _ d).2.2 (.inl m)
        exact .inl (a.trans b.symm)
      by_cases d : (graft s k r).M j i = s.M j i
      · exact (g _ hk).2 _ _ (.inr (d ▸ h)) m
      obtain ⟨a,b⟩ := (info _ _ d).2.2 (.inr m)
      exact .inl (b.trans a.symm)
    exact transfer lam hk hj eq (g _ hj) (fun _ => True) (fun _ _ => trivial)
      (fun _ _ _ => ⟨trivial,trivial⟩) (fun _ _ _ _ e => (info _ _ e).1)
  intro x
  have same : (graft s k r).M x x = s.M x x :=
    Classical.byContradiction fun h => (info _ _ h).2.1 rfl
  exact same.trans (nl x)

theorem dropEffect (hk : k ∈ s.w.keys) (g : GateRule s.w s.M k)
    (hi : i ∈ (retired s k hk).w.panel) (hj : j ∈ (retired s k hk).w.panel)
    (diff : (retired s k hk).M i j ≠ s.M i j) :
    (Impulse s.w k s.M i j ∨ Impulse s.w k s.M j i) ∧ i ≠ j := by
  change (if i ∈ shorter s.w k ∧ j ∈ shorter s.w k then
    schur s.M (R s k) (C s k) i j else 0) ≠ s.M i j at diff
  rw [ite_eq_left (show i ∈ shorter s.w k ∧ j ∈ shorter s.w k from ⟨hi,hj⟩)] at diff
  obtain ⟨l,r⟩ := changed diff
  have notSlot (x) (m : x ∈ (retired s k hk).w.panel) : ¬slot s.w k x := by
    obtain ⟨a,b⟩ := oldAway (ext hk) m
    exact fun z => z.elim a b
  have left : s.w.S k (C s k) = s.w.S k i :=
    (g.2 _ _ (.inr l) (.inr rfl)).resolve_right (notSlot _ hi)
  have right : s.w.S k (R s k) = s.w.S k j :=
    (g.2 _ _ (.inl r) (.inl rfl)).resolve_right (notSlot _ hj)
  have ne : s.w.S k i ≠ s.w.S k j := by
    rw [←left,←right]
    exact Ne.symm ((s.w.own _ hk _ hk).mpr rfl)
  refine ⟨?_,fun e => ne (congrArg (s.w.S k) e)⟩
  cases e : s.w.S k i
  · have y : s.w.S k j = true := by grind
    exact .inl ⟨.inl e,.inl y,.inr ⟨_,.inr (.inr rfl),.inl l⟩,
      .inr ⟨_,.inr (.inl rfl),.inr r⟩⟩
  have y : s.w.S k j = false := by grind
  exact .inr ⟨.inl y,.inl e,.inr ⟨_,.inr (.inl rfl),.inr r⟩,
    .inr ⟨_,.inr (.inr rfl),.inl l⟩⟩

theorem dropGuards (lam : Laminar s.w.S s.w.keys) (hk : k ∈ s.w.keys)
    (g : Guards s) (nl : NoLoop s.M) :
    Guards (retired s k hk) ∧ NoLoop (retired s k hk).M := by
  have info := fun i j a b e => dropEffect hk (g _ hk) (i:=i) (j:=j) a b e
  constructor
  · intro J hj
    obtain ⟨ne,m⟩ := s.w.unique.mem_erase_iff.mp hj
    exact transfer (w:=s.w) lam hk m ne (g _ m) (fun i => i ∈ (retired s k hk).w.panel)
      (fun _ axis => List.mem_append_right _ (slotEnd (w:=(retired s k hk).w) hj axis))
      (supported hk) (fun _ _ a b e => (info _ _ a b e).1)
  intro i
  apply Classical.byContradiction
  intro nz
  obtain ⟨m,n⟩ := supported hk _ _ nz
  exact (info _ _ m n (by rw [nl]; exact nz)).2 rfl

#print axioms turn
#print axioms mateSide
#print axioms graftEffect
#print axioms graftGuards
#print axioms dropEffect
#print axioms dropGuards

end RebuildGateMove
