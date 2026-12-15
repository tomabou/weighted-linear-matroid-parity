import ForestPatternMotion

/-!
A persistent dual invariant. It relates the actual pulse arrays to
the ordered cut family and the physical support. It does not fix a
value of the price vector or an order of future discoveries.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityProgressSlope ParityProgressNext ParityInvariantPrice
  ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} {q : Post w}
  {c : Choice} {s : Pulse P}

abbrev send (s : Pulse P) (x : Nat) : Prop := x ∈ s.R

noncomputable def view (q : Post w) (s : Pulse P) :=
  {q.front (send s) s.L with h := s.h}

def marketGraph (q : Post w) (s : Pulse P) : ParityBR.Graph Nat where
  edge i j := Touch q.table i j ∧ sep q.area s.p q.cs i j = s.a i + s.a j
  pos f := ∃ k ∈ q.cs, 0 < s.p k ∧ f = (fun i => q.area k i = true)

structure Market (q : Post w) (s : Pulse P) : Prop where
  pattern : q.Pattern (send s) s.L
  nodup : s.R.Nodup
  elapsed : 0 ≤ s.time
  rates : s.p = q.nextRate s.time
  fixed : ∀ i, q.covered i → s.a i = q.signed i
  height : ∀ i, height q.area q.cs s.a s.p i = s.h i
  dummy : ∀ k ∈ q.ds, s.a (q.pairAt k).1 + s.a (q.pairAt k).2 = s.p k
  nonneg : ∀ k ∈ q.cs, 0 ≤ s.p k
  feasible : ∀ i j, q.table i j ≠ 0 → sep q.area s.p q.cs i j ≤ s.a i + s.a j
  ledger : Ledger u sc (drop P) t.B t.N q.table s.a

theorem separatedNow (q : Post w) (p : Nat → Lex P) (b : q.between x y) :
    sep q.area p q.cs x y = depth q.area p q.cs x + depth q.area p q.cs y := by
  apply ParityProgressNext.separate
  intro k m a
  apply Bool.eq_false_iff.mpr
  intro c
  rcases q.every.mp m with rfl|h
  · have both {i : Nat} (u' : q.interior i) : q.grouped i :=
      u'.imp_right (fun e => ⟨e.1,.inl e.2⟩)
    exact b.2 ⟨both (q.inSlot.mp a),both (q.inSlot.mp c)⟩
  rw [q.oldZone h] at a c
  simp [S] at a c
  exact b.1 (a.trans c.symm)

theorem startMarket (h : Readout c q) (v : ParityPriceEvent.Valid u sc t) :
    q.Market (Executable.start u t z c) := by
  rw [startEq h]
  have f := q.finish v
  refine ⟨.seed f.1,f.2.1,Std.le_refl _,?_,fun _ _ => rfl,?_,
    fun _ m => q.dummyPrice m,q.nonnegative,?_,(q.physical v h.chosen.ready).ledger⟩
  · change rates u z = q.nextRate 0
    funext k
    rw [nextRate,along]
    cases q.turn k <;> rw [move] <;> grind
  · exact fun i => (q.priceIdentities i i).2
  intro i j nz
  have a := q.feasible v h.chosen.ready i j (.inl nz)
  rw [q.chargeEq] at a
  change sep _ (rates u z) q.cs i j ≤ q.signed i + q.signed j
  rw [(q.priceIdentities i j).1]
  exact a

#print axioms separatedNow
#print axioms startMarket

namespace Market
variable (m : q.Market s)
include m

noncomputable def dual (m : q.Market s) :
    ParityTight.Dual (q.marketGraph s) (Touch q.table) Nat (Lex P) where
  h := s.a
  S := q.area
  q := s.p
  cs := q.cs
  nonneg := m.nonneg
  feasible := by
    rintro i j (nz|nz)
    · exact m.feasible _ _ nz
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact m.feasible _ _ nz
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

theorem geometry (b : q.between x y) :
    s.a x + s.a y - sep q.area s.p q.cs x y = s.h x + s.h y := by
  rw [q.separatedNow _ b,←m.height x,←m.height y,ParityProgressWitness.height,ParityProgressWitness.height]
  grind

theorem outside : ParityGuard.Feasible (q.view s) q.table := by
  intro i j d nz
  have g := m.geometry (x:=i) (y:=j) ((q.separate (R:=send s) (L:=s.L)).mp d)
  have a := m.feasible _ _ nz
  change 0 ≤ s.h i + s.h j
  grind

theorem preserved (a : q.interior x) (b : q.interior y) :
    (q.marketGraph s).edge x y ↔ q.graph.edge x y := by
  change (Touch q.table x y ∧ sep q.area s.p q.cs x y = s.a x + s.a y) ↔ _
  rw [m.fixed x (.inl a),m.fixed y (.inl b),m.rates,q.sameRate a b]
  rfl

theorem positiveCuts (p : 0 < s.time) (f : Nat → Prop) :
    (q.marketGraph s).pos f ↔ q.graph.pos f ∨ f = q.interior := by
  change (∃ k ∈ q.cs, 0 < s.p k ∧ f = (fun i => q.area k i = true)) ↔ _
  rw [m.rates]
  exact q.afterPos (R:=send s) (L:=s.L) p f

theorem interiorHeight (a : q.interior x) : s.h x = q.reduced x - s.time := by
  rw [←m.height x,m.rates]
  have eq : s.a x = q.nextSigned (send s) s.L s.time x :=
    (m.fixed _ (.inl a)).trans (q.still _ a).symm
  rw [ParityProgressWitness.height,eq,←ParityProgressWitness.height,nextSigned,nextRate,ParityClipRay.speed (m.pattern.speed x),
    (q.priceIdentities x x).2,q.plusAt.mpr (show q.positive (send s) x from .inr a),move]

theorem motion (ok : Prepared q) (δ : Lex P) :
    Motion (ParityCollision.lines u) t.B q.area q.ds q.us q.zs q.pairAt s.a
      (along s.a (q.vertex (send s) s.L) δ) s.p (along s.p q.turn δ) δ where
  real := fun k _ _ h => q.constant k h
  unique := (List.nodup_append.mp (List.nodup_append.mp q.noDup).1).1
  dummy := fun _ h j hj => q.dummyCross j hj (List.mem_append_left _ h)
  outside := fun _ a b => (List.nodup_append.mp (List.nodup_append.mp q.noDup).1).2.2 _ b _ a rfl
  normal := fun _ a _ he h => q.normalSource ok a he h
  sparse := fun k _ => q.denseSparse ok k
  separate := fun e _ _ => q.separateUs e.1
  df3 := m.dummy
  df3' := fun _ a => balance (q.dummyMotion m.pattern a) (m.dummy _ a) δ
  held := by intro k a; rw [along,turn,ite_eq_left a,move]
  raise := by intro k a; rw [along,q.raised (List.mem_append_right _ a),move]
  pair := fun _ he n => conserve (q.balancedMotion m.pattern he n) s.a δ
  source := by
    intro e he h i hi
    rw [along,q.sourceMotion ok m.pattern he h i hi]
    split <;> rfl

noncomputable def ray (m : q.Market s) (v : ParityPriceEvent.Valid u sc t)
    (ok : Prepared q) :
    Ray (ParityCollision.lines u) t.B q.area q.pairAt q.ds q.us q.zs (q.view s)
      s.a s.p [] (q.duty (send s) s.L) q.table where
  vert := along s.a (q.vertex (send s) s.L)
  cut := along s.p q.turn
  motion := fun δ _ => m.motion ok δ
  nonneg := m.nonneg
  positive := by simp
  prices := by
    intro δ p k _
    left
    rw [along,turn]
    split <;> simp only [move] <;> grind
  speed := by
    intro δ _ i
    change ParityProgressWitness.height q.area q.cs _ _ i = _
    rw [ParityClipRay.speed (m.pattern.speed i),m.height]
    rfl
  contact := fun _ _ _ _ => ⟨rfl,rfl⟩
  localDF := fun i j nz _ => m.feasible i j nz
  internal := fun _ _ _ _ e h =>
    stationary (q.internalMotion v m.pattern e
      (fun a => h ((q.separate (R:=send s) (L:=s.L)).mpr a))) _ _ _
#print axioms geometry
#print axioms outside
#print axioms preserved
#print axioms positiveCuts
#print axioms interiorHeight
#print axioms motion

end Market
end ForestLine.Post
