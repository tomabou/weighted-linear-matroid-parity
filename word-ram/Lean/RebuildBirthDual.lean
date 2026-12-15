import RebuildSegment
/-! For an oriented, tight entrance of a newly formed child, compute
the normalized border and prove global support and feasibility. This
also handles the transposed orientation. -/
namespace RebuildBirthDual
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildGraftDual RebuildBorderShape
  RebuildDropDual RebuildChildren RebuildBirth RebuildSegment

variable {F P : Type} [Field F] {A : Nat → Nat → F} {U : Nat → Bool}
  {r g t d i j k : Nat} {s : State F P}

theorem lift (R : Nat → Nat → Prop)
    (old : ∀ i j, A i j ≠ 0 → R i j) (pair : R t d)
    (tip : ∀ j, U j = true → A r j ≠ 0 → R t j)
    (bud : ∀ i, U i = false → A i g ≠ 0 → R i d)
    (both : ∀ i j, U i = false → U j = true → A i g ≠ 0 → A r j ≠ 0 → R i j)
    (nz : ParityInsert.create false U U A r g t d i j ≠ 0) : R i j := by
  have left (x) (h : ParityInsert.external U A g x ≠ 0) : U x = false ∧ A x g ≠ 0 := by
    cases a : U x <;> simp [ParityInsert.external,a] at h ⊢
    exact h
  have right (y) (h : ParityInsert.alpha U A r g y ≠ 0) : U y = true ∧ A r y ≠ 0 := by
    cases b : U y <;> simp [ParityInsert.alpha,b] at h ⊢
    intro e
    exact h (by rw [e,Field.div_eq_mul_inv]; grind)
  by_cases x : i = t
  · subst i
    by_cases y : j = d
    · subst j; exact pair
    simp [ParityInsert.create,ParityInsert.border,y] at nz
    exact tip _ (right _ nz).1 (right _ nz).2
  by_cases y : j = d
  · subst j
    simp [ParityInsert.create,ParityInsert.border,x] at nz
    exact bud _ (left _ nz).1 (left _ nz).2
  by_cases z : A i j = 0
  · simp only [ParityInsert.create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,
      ite_eq_right x,ite_eq_right y,z] at nz
    obtain ⟨outside,l⟩ := left i (fun e => nz (by rw [e]; grind))
    obtain ⟨inside,m⟩ := right j (fun e => nz (by rw [e]; grind))
    exact both _ _ outside inside l m
  exact old _ _ z

variable [IntModule P] [LE P]
def Okay (s : State F P) (i j : Nat) :=
  i ∈ s.w.panel ∧ j ∈ s.w.panel ∧ sep s.w.S s.p.q s.cs i j ≤ s.p.a i + s.p.a j

omit [Field F] in
theorem flip (x : Okay s i j) : Okay s j i := by
  refine ⟨x.2.1,x.1,?_⟩
  rw [ParityTight.sep_symm s.w.S s.p.q s.cs j i,AddCommMonoid.add_comm (s.p.a j)]
  exact x.2.2

theorem okay (v : Feasible s.w s.cs s.M s.p) (nz : s.M i j ≠ 0) : Okay s i j :=
  ⟨(v.support _ _ nz).1,(v.support _ _ nz).2,v.dual _ _ nz⟩

variable (h : Seed s k)
include h
omit [LE P] in
theorem slotPanel (r g i : Nat) (x : slot s.w k i) : i ∈ (born h r g).w.panel :=
  List.mem_append_right _ (slotEnd (w:=enlarged h) (k:=k) List.mem_cons_self x)

theorem pair [Std.IsLinearOrder P] (r g : Nat) : Okay (born h r g) (tip s.w k) (bud s.w k) := by
  refine ⟨slotPanel h _ _ _ (tipSlot _ _),slotPanel h _ _ _ (budSlot _ _),?_⟩
  rw [separations (border h r g),pairZero h,tipPrice,budPrice]
  rw [AddCommMonoid.add_comm,AddCommGroup.neg_add_cancel]
  grind

theorem inherited (r g : Nat) (x : Okay s i j) : Okay (born h r g) i j := by
  refine ⟨insidePanel (ext h _ _) x.1,insidePanel (ext h _ _) x.2.1,?_⟩
  rw [separations (border h r g),oldPrice _ _ _ x.1,oldPrice _ _ _ x.2.1]
  exact x.2.2

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem readColumn (orig : ∀ i j, A i j ≠ 0 → Okay s i j)
    (out : s.w.S k r = false) (ing : s.w.S k g = true)
    (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g)
    (nz : ParityInsert.create false (s.w.S k) (s.w.S k) A r g (tip s.w k) (bud s.w k) i j ≠ 0) :
    Okay (born h r g) i j := by
  refine lift (A:=A) (Okay (born h r g)) (fun x y e => inherited h r g (orig x y e)) (pair h r g) ?_ ?_ ?_ nz
  · intro y inner nz'
    obtain ⟨_,hy,m⟩ := orig _ _ nz'
    refine ⟨slotPanel h _ _ _ (tipSlot _ _),insidePanel (ext h _ _) hy,?_⟩
    rw [separations (border h r g),tipPrice,oldPrice _ _ _ hy]
    exact rightFee h out inner m
  · intro x outer nz'
    obtain ⟨hx,_,m⟩ := orig _ _ nz'
    refine ⟨insidePanel (ext h _ _) hx,slotPanel h _ _ _ (budSlot _ _),?_⟩
    rw [separations (border h r g),budPrice,oldPrice _ _ _ hx]
    exact leftFee h out ing outer tie m
  intro x y outer inner left right
  obtain ⟨hx,_,l⟩ := orig _ _ left
  obtain ⟨_,hy,m⟩ := orig _ _ right
  exact inherited h r g ⟨hx,hy,mixed h out ing outer inner tie l m⟩

theorem newEntry (v : Feasible s.w s.cs s.M s.p)
    (out : s.w.S k r = false) (ing : s.w.S k g = true)
    (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g)
    (nz : (born h r g).M i j ≠ 0) : Okay (born h r g) i j := by
  change createMatrix s k r g i j ≠ 0 at nz
  cases y : s.w.S k (R s k)
  · apply flip
    apply readColumn h (A:=ParityProjection.turn s.M)
      (fun _ _ a => flip (okay v a)) out ing tie
    unfold createMatrix at nz
    rw [y,Bool.not_false,ParityInsert.transpose] at nz
    change s.w.S k (s.w.t k).1 = false at y
    rw [tip,bud,ite_eq_right (by simp [y]),ite_eq_right (by simp [y])]
    exact nz
  apply readColumn h (A:=s.M) (fun _ _ a => okay v a) out ing tie
  unfold createMatrix at nz
  rw [y,Bool.not_true] at nz
  change s.w.S k (s.w.t k).1 = true at y
  rw [tip,bud,ite_eq_left y,ite_eq_left y]
  exact nz

theorem bornValid (v : Feasible s.w s.cs s.M s.p)
    (out : s.w.S k r = false) (ing : s.w.S k g = true)
    (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g) :
    let b := born h r g
    Feasible b.w b.cs b.M b.p := by
  let b := born h r g
  let br := border h r g
  have all := fun i j e => newEntry h v out ing tie (i:=i) (j:=j) e
  refine ⟨b.keys,b.nd,fun _ _ e => ⟨(all _ _ e).1,(all _ _ e).2.1⟩,?_,
    fun _ _ e => (all _ _ e).2.2,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · rw [br.zero]; grind
    rw [br.oldQ _ m]
    exact v.nonneg _ m
  intro j m
  rcases List.mem_cons.mp m with rfl|old
  · rw [br.zero]
    exact br.pair
  have x : (s.w.t j).1 ∈ s.w.panel :=
    List.mem_append_right _ (slotEnd old (.inl rfl))
  have y : (s.w.t j).2 ∈ s.w.panel :=
    List.mem_append_right _ (slotEnd old (.inr rfl))
  rw [br.wires,br.oldA _ x,br.oldA _ y,br.oldQ _ (s.keys old)]
  exact v.paid _ old

#print axioms lift
#print axioms flip
#print axioms okay
#print axioms slotPanel
#print axioms pair
#print axioms inherited
#print axioms readColumn
#print axioms newEntry
#print axioms bornValid

end RebuildBirthDual
