import ForestDialShape

/-!
The vertex/cut velocities yield an honest Motion on every reachable
scan prefix. Positive-neutral closure is needed only for the later
existence and selection of a first positive event.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityProgressSlope
open Classical hiding choice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} (q : Post w)
  {R : Nat → Prop} {L : List Nat} {e : Nat × Nat}

theorem budVelocity (run : q.Reach R L) : q.vertex R L (bud u) = .minus := by
  have no : ¬q.positive R (bud u) := by
    rintro (m|m)
    · exact (fresh (active run _ m).1).2 rfl
    exact q.budOff (.inl m)
  have absent : bud u / 2 ∉ L :=
    fun m => (fresh (u:=u) (k:=bud u) (passive run _ m).1).2 rfl
  rw [vertex,ite_eq_right q.budOff,duty,ite_eq_right no,ite_eq_right absent]

theorem tipVelocity (np : q.parent ≠ none) : q.vertex R L (tip u) = .idle :=
  ite_eq_left (.inl (.inr ⟨np,rfl⟩))

theorem dummyVelocity (run : q.Reach R L) (m : k ∈ q.ds) :
    ParityClipRay.rate (q.vertex R L (q.pairAt k).1) +
      ParityClipRay.rate (q.vertex R L (q.pairAt k).2) = ParityClipRay.rate (q.turn k) := by
  rw [q.raised (List.mem_append_left _ m)]
  obtain ⟨rfl,np⟩ := q.slotDs.mp m
  rw [pairAt,ite_eq_left rfl,pack]
  split <;> simp [q.tipVelocity np,q.budVelocity run,ParityClipRay.rate]

theorem sourceVelocity (ok : Prepared q) (run : q.Reach R L)
    (he : e ∈ ParityCollision.lines u) (src : ParityDefect.single t.B e = true)
    (i : Nat) (hi : i=e.1 ∨ i=e.2) :
    q.vertex R L i =
      if (q.us.filter (fun k => q.area k e.1)).isEmpty then .plus else .idle := by
  have eq : i/2 = e.1/2 := hi.elim (fun t => t ▸ rfl)
    (fun t => t.symm ▸ (ParityPriceMotion.real u he).symm)
  have plusI : q.positive R i := by
    apply Or.inl
    apply q.keep run
    apply Or.inr
    rw [plus,eq]
    exact ⟨List.mem_range.mpr (circ u he).2,.inl (by rw [source,(circ u he).1]; exact src)⟩
  have one (k : Nat) : q.area k i = q.area k e.1 :=
    hi.elim (fun h => by rw [h]) (fun h => by rw [h,q.constant _ he])
  have iff : (q.us.filter (fun k => q.area k e.1)).isEmpty = true ↔ ¬q.covered i := by
    rw [List.isEmpty_iff,List.filter_eq_nil_iff,q.coveredIff]
    constructor
    · rintro h ⟨k,m,a⟩
      rw [one] at a
      rcases List.mem_append.mp m with m|m
      · exact Bool.false_ne_true ((q.normalSource ok m he src).symm.trans a)
      exact h _ m a
    intro h k m a
    exact h ⟨k,List.mem_append_right _ m,by rw [one,a]⟩
  rw [vertex,q.plusAt.mpr plusI]
  split <;> grind

theorem balancedPair (run : q.Reach R L)
    (he : e ∈ ParityCollision.lines u) (norm : ParityDefect.single t.B e = false) :
    ParityClipRay.rate (q.vertex R L e.1) + ParityClipRay.rate (q.vertex R L e.2) = 0 := by
  have eq := ParityPriceMotion.real u he
  have m₁ : e.1/2 ∈ ids u := List.mem_range.mpr (circ u he).2
  have m₂ : e.2/2 ∈ ids u := eq ▸ m₁
  have ns : source t.B (e.1/2) = false := by rw [source,(circ u he).1,norm]
  have notCut : e.1/2 ∉ cuts u t := fun m => Bool.false_ne_true (ns.symm.trans (enabled u t _ m).2)
  by_cases inner : q.lines (e.1/2)
  · have left : q.covered e.1 := .inl (.inl inner)
    have right : q.covered e.2 := .inl (.inl (eq ▸ inner))
    rw [vertex,ite_eq_left left,vertex,ite_eq_left right]
    rfl
  have uncovered₁ : ¬q.covered e.1 :=
    fun h => inner ((q.interiorReal m₁).mp (h.resolve_right notCut))
  have uncovered₂ : ¬q.covered e.2 :=
    fun h => inner (eq.symm ▸ (q.interiorReal m₂).mp (h.resolve_right (eq ▸ notCut)))
  have p₁ : q.positive R e.1 ↔ R e.1 :=
    ⟨fun h => h.resolve_right (fun m => uncovered₁ (.inl m)),Or.inl⟩
  have p₂ : q.positive R e.2 ↔ R e.2 :=
    ⟨fun h => h.resolve_right (fun m => uncovered₂ (.inl m)),Or.inl⟩
  rw [vertex,ite_eq_right uncovered₁,vertex,ite_eq_right uncovered₂,duty,duty,p₁,p₂,←eq]
  by_cases idle : e.1/2 ∈ L
  · have n₁ : ¬R e.1 := fun m => (active run _ m).2 idle
    have n₂ : ¬R e.2 := fun m => (active run _ m).2 (eq ▸ idle)
    rw [ite_eq_right n₁,ite_eq_right n₂,ite_eq_left idle]
    rfl
  have paired := q.senderPair run m₁ inner ns idle
  have mateEq : mate e.1 = e.2 := by
    obtain ⟨j,_,rfl⟩ := ParityPriceDigits.paired u _ he
    unfold mate pair; omega
  rw [mateEq] at paired
  by_cases r : R e.2
  · rw [ite_eq_right (fun h => paired.mp h r),ite_eq_left r,ite_eq_right idle]; rfl
  rw [ite_eq_left (paired.mpr r),ite_eq_right r,ite_eq_right idle]; rfl

theorem motion (ok : Prepared q) (run : q.Reach R L) (δ : Lex P) :
    Motion (ParityCollision.lines u) t.B q.area q.ds q.us q.zs q.pairAt q.signed
      (along q.signed (q.vertex R L) δ) (rates u z) (along (rates u z) q.turn δ) δ where
  real := fun k _ _ m => q.constant k m
  unique := (List.nodup_append.mp (List.nodup_append.mp q.noDup).1).1
  dummy := fun _ m j hj => q.dummyCross j hj (List.mem_append_left _ m)
  outside := fun _ a b => (List.nodup_append.mp (List.nodup_append.mp q.noDup).1).2.2 _ b _ a rfl
  normal := fun _ m _ he s => q.normalSource ok m he s
  sparse := fun k _ => q.denseSparse ok k
  separate := fun e _ _ => q.separateUs e.1
  df3 := fun _ m => q.dummyPrice m
  df3' := fun _ m => balance (q.dummyVelocity run m) (q.dummyPrice m) δ
  held := by intro k m; rw [along,turn,ite_eq_left m,move]
  raise := by intro k m; rw [along,q.raised (List.mem_append_right _ m),move]
  pair := fun _ he n => conserve (q.balancedPair run he n) q.signed δ
  source := by
    intro e he s i hi
    rw [along,q.sourceVelocity ok run he s i hi]
    split <;> rfl
#print axioms budVelocity
#print axioms tipVelocity
#print axioms dummyVelocity
#print axioms sourceVelocity
#print axioms balancedPair
#print axioms motion

end ForestLine.Post
