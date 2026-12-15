import ForestPattern

/-!
Velocity balances after arbitrary further discoveries. No equality
with the prices of the initial contraction is used.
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

theorem dummyMotion (run : q.Pattern R L) (m : k ∈ q.ds) :
    ParityClipRay.rate (q.vertex R L (q.pairAt k).1) +
      ParityClipRay.rate (q.vertex R L (q.pairAt k).2) = ParityClipRay.rate (q.turn k) := by
  rw [q.raised (List.mem_append_left _ m)]
  obtain ⟨rfl,np⟩ := q.slotDs.mp m
  rw [pairAt,ite_eq_left rfl,pack]
  split <;> simp [q.tipVelocity np,run.bud,ParityClipRay.rate]

theorem sourceMotion (ok : Prepared q) (run : q.Pattern R L)
    (he : e ∈ ParityCollision.lines u) (src : ParityDefect.single t.B e = true)
    (i : Nat) (hi : i=e.1 ∨ i=e.2) :
    q.vertex R L i =
      if (q.us.filter (fun k => q.area k e.1)).isEmpty then .plus else .idle := by
  have eq : i/2 = e.1/2 := hi.elim (fun t => t ▸ rfl)
    (fun t => t.symm ▸ (ParityPriceMotion.real u he).symm)
  have plusI : q.positive R i := by
    apply Or.inl
    apply run.keep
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

theorem balancedMotion (run : q.Pattern R L)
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
  · have n₁ : ¬R e.1 := fun m => (run.axes _ m).2 idle
    have n₂ : ¬R e.2 := fun m => (run.axes _ m).2 (eq ▸ idle)
    rw [ite_eq_right n₁,ite_eq_right n₂,ite_eq_left idle]
    rfl
  have paired := run.pair m₁ inner ns idle
  have mateEq : mate e.1 = e.2 := by
    obtain ⟨j,_,rfl⟩ := ParityPriceDigits.paired u _ he
    unfold mate pair; omega
  rw [mateEq] at paired
  by_cases r : R e.2
  · rw [ite_eq_right (fun h => paired.mp h r),ite_eq_left r,ite_eq_right idle]; rfl
  rw [ite_eq_left (paired.mpr r),ite_eq_right r,ite_eq_right idle]; rfl

theorem internalMotion (v : ParityPriceEvent.Valid u sc t) (run : q.Pattern R L)
    (nz : q.table x y ≠ 0) (same : ¬q.between x y) :
    ParityClipRay.rate (q.vertex R L x) + ParityClipRay.rate (q.vertex R L y) =
      sep q.area (ParityClipRay.rate ∘ q.turn) q.cs x y := by
  by_cases gx : q.grouped x
  · have gy : q.grouped y :=
      Classical.byContradiction (fun n => same ⟨fun eq => n ((q.groupEq eq).mp gx),fun h => n h.2⟩)
    by_cases isBud : x = bud u ∨ y = bud u
    · obtain ⟨np,order⟩ := q.budSelf v nz gx gy isBud
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [q.tipVelocity np,run.bud,q.dummyFee np]; rfl
      rw [q.tipVelocity np,run.bud,ParityTight.sep_symm,q.dummyFee np]; rfl
    have a : q.interior x := by unfold grouped at gx; unfold interior; grind
    have b : q.interior y := by unfold grouped at gy; unfold interior; grind
    rw [vertex,ite_eq_left (show q.covered x from .inl a),vertex,
      ite_eq_left (show q.covered y from .inl b),q.uncharged a b]
    rfl
  have eq : x/2 = y/2 := Classical.byContradiction (fun n => same ⟨n,fun h => gx h.1⟩)
  have cut := q.outsideSelf v nz eq gx
  have hx : x/2 ∈ ids u := (List.mem_filter.mp cut).1
  have zero : sep q.area (ParityClipRay.rate ∘ q.turn) q.cs x y = 0 := by
    apply ParityClipRay.no_cut
    intro k _ ne
    exact False.elim (ne (Bool.eq_iff_iff.mpr (by
      rw [q.incidence _ hx,q.incidence _ (eq ▸ hx),eq])))
  rw [vertex,ite_eq_left (show q.covered x from .inr cut),vertex,
    ite_eq_left (show q.covered y from .inr (eq ▸ cut)),zero]
  rfl

#print axioms dummyMotion
#print axioms sourceMotion
#print axioms balancedMotion
#print axioms internalMotion

end ForestLine.Post
