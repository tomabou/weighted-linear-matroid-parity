import RebuildGateMove
import RebuildBirthDual
/-! The actual border establishes both halves of BT2 on its own slot
and preserves both halves at every other slot. -/
namespace RebuildGateBirth
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildChildren RebuildBorderShape
  RebuildGraft RebuildGraftDual RebuildRetire RebuildGateGeometry RebuildGateMove
  RebuildBirth RebuildDropDual

variable {F P : Type} [Field F] {M : Nat → Nat → F} {s : State F P}
  {w : World} {k i j r g x y : Nat}

def NewEdge (w : World) (k : Nat) (M : Nat → Nat → F) (i j : Nat) :=
  Impulse w k M i j ∧ i ≠ j ∧
    (slot w k i → w.S k i = w.S k j ∨ slot w k j) ∧
    (slot w k j → w.S k j = w.S k i ∨ slot w k i)

theorem back (h : NewEdge w k (ParityProjection.turn M) i j) : NewEdge w k M i j := by
  obtain ⟨⟨x,y,m,n⟩,t⟩ := h
  refine ⟨⟨x,y,?_,?_⟩,t⟩
  · rcases m with slot|⟨v,q,e⟩
    · exact .inl slot
    exact .inr ⟨v,q,e.symm⟩
  rcases n with slot|⟨u,q,e⟩
  · exact .inl slot
  exact .inr ⟨u,q,e.symm⟩

theorem freshColumn (hk : k ∈ w.keys)
    (absent : ∀ x y, M x y ≠ 0 → ¬slot w k x ∧ ¬slot w k y)
    (out : w.S k r = false) (ing : w.S k g = true)
    (diff : ParityInsert.create false (w.S k) (w.S k) M r g (tip w k) (bud w k) i j ≠ M i j) :
    NewEdge w k M i j := by
  have left (u) (h : ParityInsert.external (w.S k) M g u ≠ 0) :
      w.S k u = false ∧ M u g ≠ 0 := by
    cases a : w.S k u <;> simp [ParityInsert.external,a] at h ⊢
    exact h
  have right (v) (h : ParityInsert.alpha (w.S k) M r g v ≠ 0) :
      w.S k v = true ∧ M r v ≠ 0 := by
    cases b : w.S k v <;> simp [ParityInsert.alpha,b] at h ⊢
    intro e
    exact h (by rw [e,Field.div_eq_mul_inv]; grind)
  obtain ⟨ti,bu⟩ := sides hk
  have neq : tip w k ≠ bud w k :=
    fun e => Bool.false_ne_true (bu.symm.trans ((congrArg (w.S k) e.symm).trans ti))
  by_cases x : i = tip w k
  · subst i
    by_cases y : j = bud w k
    · subst j
      exact ⟨⟨.inr (tipSlot _ _),.inr (budSlot _ _),.inl (tipSlot _ _),.inl (budSlot _ _)⟩,
        neq,fun _ => .inr (budSlot _ _),fun _ => .inr (tipSlot _ _)⟩
    have z : M (tip w k) j = 0 :=
      Classical.byContradiction fun e => (absent _ _ e).1 (tipSlot _ _)
    simp [ParityInsert.create,ParityInsert.border,y,z] at diff
    obtain ⟨iy,edge⟩ := right _ diff
    have n := (absent _ _ edge).2
    exact ⟨⟨.inr (tipSlot _ _),.inl iy,.inl (tipSlot _ _),.inr ⟨r,.inl out,.inr edge⟩⟩,
      fun e => n (e ▸ tipSlot _ _),fun _ => .inl (ti.trans iy.symm),fun h => False.elim (n h)⟩
  by_cases y : j = bud w k
  · subst j
    have z : M i (bud w k) = 0 :=
      Classical.byContradiction fun e => (absent _ _ e).2 (budSlot _ _)
    simp [ParityInsert.create,ParityInsert.border,x,z] at diff
    obtain ⟨ix,edge⟩ := left _ diff
    have n := (absent _ _ edge).1
    exact ⟨⟨.inl ix,.inr (budSlot _ _),.inr ⟨g,.inl ing,.inl edge⟩,.inl (budSlot _ _)⟩,
      fun e => n (e.symm ▸ budSlot _ _),fun h => False.elim (n h),fun _ => .inl (bu.trans ix.symm)⟩
  simp only [ParityInsert.create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,
    ite_eq_right x,ite_eq_right y] at diff
  obtain ⟨outside,l⟩ := left i (fun e => diff (by rw [e]; grind))
  obtain ⟨inside,m⟩ := right j (fun e => diff (by rw [e]; grind))
  exact ⟨⟨.inl outside,.inl inside,.inr ⟨g,.inl ing,.inl l⟩,.inr ⟨r,.inl out,.inr m⟩⟩,
    fun e => Bool.false_ne_true (outside.symm.trans ((congrArg (w.S k) e).trans inside)),
    fun h => False.elim ((absent _ _ l).1 h),fun h => False.elim ((absent _ _ m).2 h)⟩

variable [IntModule P] (h : Seed s k)
include h
theorem absent (support : Supported s) (m : s.M i j ≠ 0) :
    ¬slot (enlarged h) k i ∧ ¬slot (enlarged h) k j := by
  obtain ⟨x,y⟩ := support _ _ m
  obtain ⟨a,b⟩ := oldAway (RebuildBirth.ext h 0 0) x
  obtain ⟨u,v⟩ := oldAway (RebuildBirth.ext h 0 0) y
  exact ⟨fun e => e.elim a b,fun e => e.elim u v⟩

theorem birthEffect (support : Supported s) (out : s.w.S k r = false)
    (ing : s.w.S k g = true) (diff : (born h r g).M i j ≠ s.M i j) :
    NewEdge (enlarged h) k s.M i j ∨ NewEdge (enlarged h) k s.M j i := by
  have hk : k ∈ (enlarged h).keys := List.mem_cons_self
  change createMatrix s k r g i j ≠ s.M i j at diff
  unfold createMatrix at diff
  cases e : s.w.S k (R s k)
  · right
    rw [e,Bool.not_false,ParityInsert.transpose] at diff
    apply back
    refine freshColumn hk (M:=ParityProjection.turn s.M) (fun _ _ m => (absent h support m).symm)
      (r:=r) (g:=g) out ing ?_
    change ParityInsert.create false (s.w.S k) (s.w.S k) (ParityProjection.turn s.M)
      r g (tip s.w k) (bud s.w k) j i ≠ s.M i j
    unfold R at e
    rw [tip,bud,ite_eq_right (by simp [e]),ite_eq_right (by simp [e])]
    exact diff
  left
  rw [e,Bool.not_true] at diff
  refine freshColumn hk (M:=s.M) (fun _ _ m => absent h support m) (r:=r) (g:=g) out ing ?_
  change ParityInsert.create false (s.w.S k) (s.w.S k) s.M
    r g (tip s.w k) (bud s.w k) i j ≠ s.M i j
  unfold R at e
  rw [tip,bud,ite_eq_left e,ite_eq_left e]
  exact diff

theorem birthGuards (support : Supported s) (coh : Coherent s.w s.cs)
    (old : Guards s) (nl : NoLoop s.M)
    (out : s.w.S k r = false) (ing : s.w.S k g = true) :
    Guards (born h r g) ∧ NoLoop (born h r g).M := by
  let b := born h r g
  have hk : k ∈ b.w.keys := List.mem_cons_self
  have lam : Laminar b.w.S b.w.keys :=
    fun _ m _ n => (coherent h r g coh).lam _ (b.keys m) _ (b.keys n)
  have info := fun i j e => birthEffect h support out ing (i:=i) (j:=j) e
  constructor
  · intro J hj
    by_cases eq : J = k
    · subst J
      refine ⟨(RebuildBirth.border h r g).nz,?_⟩
      intro i j hit a
      rcases hit with e|e
      · have diff : b.M i j ≠ s.M i j := fun q => (absent h support (q ▸ e)).1 a
        rcases info i j diff with f|f
        · exact f.2.2.1 a
        exact f.2.2.2 a
      have diff : b.M j i ≠ s.M j i := fun q => (absent h support (q ▸ e)).2 a
      rcases info j i diff with f|f
      · exact f.2.2.2 a
      exact f.2.2.1 a
    have m := (List.mem_cons.mp hj).resolve_left eq
    exact transfer (w:=b.w) (M:=s.M) (N:=b.M) lam hk hj eq (old _ m)
      (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => ⟨trivial,trivial⟩)
      (fun i j _ _ e => (info i j e).imp And.left And.left)
  intro i
  have same : b.M i i = s.M i i := by
    apply Classical.byContradiction
    intro d
    exact (info i i d).elim (fun f => f.2.1 rfl) (fun f => f.2.1 rfl)
  exact same.trans (nl i)

#print axioms back
#print axioms freshColumn
#print axioms absent
#print axioms birthEffect
#print axioms birthGuards

end RebuildGateBirth
