import ForestBorder

/-!
The strengthened selector additionally retains tightness of the actual
pivot edge and certifies whether the consumed lines contain exactly
one source (no pivot) or no source at all (normal pivot).
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGrowth
  ParityGrowthSolve ParityGrowthFork ParityGrowthLift ParitySenderTrack
  ParityPricePlain ForestChain ForestTransport

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  (w : Certificate u sc t z)

inductive Prepared {w : Certificate u sc t z} (q : Post w) : Prop where
  | source (par : q.parent = none) (gate : q.gate = none)
      (k : Nat) (inside : q.lines k) (src : source t.B k = true)
      (only : ∀ j, q.lines j → source t.B j = true → j = k)
  | normal (r : Axis u t z) (g : Nat) (par : q.parent = some r) (gate : q.gate = some g)
      (out : ¬q.lines (r.val/2)) (ing : q.lines (g/2))
      (edge : ParityNonzero.edge t.M t.B t.N r.val g) (tight : z.h r.val + z.h g = 0)
      (normal : ∀ j, q.lines j → source t.B j = false)

variable {i j : Nat} {A : Nat → Prop} {a : Segment Nat (ids u) (coeff t.B) A}
  (m : Meeting u sc t z i j A a)

include m in
theorem equalReady (eq : i = j) : ∃ q : Post w, Prepared q ∧ q.lines = A ∧
    q.parent.map axis = some i ∧ q.gate = some a.b.last := by
  subst j
  let r : Axis u t z := ⟨i,m.left⟩
  have out : ¬A (i/2) := fun bad => Nat.lt_irrefl _ (m.above _ bad)
  have gate : A (a.b.last/2) := (m.point _).mp (.inr a.b.terminal)
  have no (x : Nat) (hx : (frame u t.B z.h z.forest).role x = .plus) : x ≠ a.b.last :=
    fun e => m.gate (e ▸ hx)
  have e : Edit (old w) axis a.close A (some r) := {
    retains := fun v h => ⟨(m.point _).mpr h,no _ v.property⟩
    disjoint := separate w A
    top := m.above
    roots := by intro e'; contradiction
    signs := fun _ _ _ _ hx hy => Node.signs a.closeNormal hx hy
  }
  have first : a.close.live z.x ∨ z.x = i := by
    rcases m.ends _ (.inl rfl) with hx|x|x
    · exact .inl ⟨hx,no _ m.first⟩
    · exact .inr x
    exact .inr x
  have second : a.close.live z.y ∨ z.y = i := by
    rcases m.ends _ (.inr rfl) with hy|y|y
    · exact .inl ⟨hy,no _ m.second⟩
    · exact .inr y
    exact .inr y
  have liveAll (x : Nat) : a.close.live x ↔ A (x/2) ∧ some a.b.last ≠ some x := by
    change a.point x ∧ x ≠ a.b.last ↔ A (x/2) ∧ some a.b.last ≠ some x
    rw [m.point]
    simp [ne_comm]
  have ends : Ends (s:=old w) a.close ((some r).map axis) z.x z.y := by
    rcases first with fx|fx <;> rcases second with fy|fy
    · exact .inl ⟨fx,fy⟩
    · exact .inr (.inl ⟨fx,by rw [fy]; rfl⟩)
    · exact .inr (.inr ⟨fy,by rw [fx]; rfl⟩)
    exact (m.distinct (by rw [fx,fy])).elim
  let q : Post w := ⟨A,fun k hk => (active w m k hk).imp_right Or.inr,a.close,some r,some a.b.last,.inr ⟨r,_,rfl,rfl,out,gate,m.edge⟩,
    liveAll,e,a.closePrice m.pay m.entry m.exit,ends,m.tight⟩
  refine ⟨q,.normal r a.b.last rfl rfl out gate m.edge m.entry ?_,rfl,rfl,rfl⟩
  intro k hk
  obtain ⟨u',p⟩ := Option.ne_none_iff_exists'.mp (active w m k hk).2
  exact (w.law.ok _ u' p).2.1

include m in
theorem differentReady (ne : i ≠ j) : ∃ q : Post w, Prepared q ∧
    q.lines = (fun k => k = i/2 ∨ A k) ∧ q.parent.map axis = none ∧ q.gate = none := by
  have hk := ((plus u t.B z.h z.forest i).mp m.left).1
  have src := m.sourceAt ne
  let n := rootNode t.B (i/2) hk src
  have ca : Apart (fun k => k = i/2) A := by
    intro k he ha
    subst k
    exact Nat.lt_irrefl _ (m.above _ ha)
  have dis : Apart n.live a.point := fun x hx hy => ca _ hx ((m.point x).mp hy)
  have hc : n.live i := rfl
  have hd : n.live j := m.same.symm
  let y := n.fork a ca dis i j hc hd ne
  let B := fun k => k = i/2 ∨ A k
  have vis (x : Nat) : y.live x ↔ B (x/2) := or_congr Iff.rfl (m.point x)
  have e : Edit (old w) axis y B none := {
    retains := fun v h => (vis _).mpr h
    disjoint := separate w B
    top := fun _ _ => Nat.zero_le _
    roots := fun _ v _ hz => ForestPlain.visible v.val (hz _)
    signs := by intro _ hr; contradiction
  }
  have both (x : Nat) (hx : x = z.x ∨ x = z.y) : y.live x := by
    rcases m.ends x hx with hx|rfl|rfl
    · exact .inr hx
    · exact .inl hc
    exact .inl hd
  have reached : ∀ k, B k → k ∈ ids u ∧
      (source t.B k = true ∨ z.forest.parent k ≠ none) := by
    rintro k (e|ek)
    · rw [e]; exact ⟨hk,.inl src⟩
    exact (active w m k ek).imp_right Or.inr
  let q : Post w := ⟨B,reached,y,none,none,.inl ⟨rfl,rfl⟩,
    fun x => by simp [vis x],e,
    n.forkPrice a ca dis i j hc hd ne (rootPrice w hk src) m.pay m.entry m.exit,
    .inl ⟨both _ (.inl rfl),both _ (.inr rfl)⟩,m.tight⟩
  refine ⟨q,.source rfl rfl (i/2) (.inl rfl) src ?_,rfl,rfl,rfl⟩
  rintro k (e|ek) sk
  · exact e
  obtain ⟨u',p⟩ := Option.ne_none_iff_exists'.mp (active w m k ek).2
  rw [(w.law.ok _ u' p).2.1] at sk
  contradiction

theorem buildReady (v : ParityPriceEvent.Valid u sc t) (common : ParityRaw.common u z) :
    ∃ q : Post w, Prepared q := by
  obtain ⟨i,j,A,a,m⟩ := extract w v common
  by_cases eq : i = j
  · obtain ⟨q,hq,_⟩ := equalReady w m eq
    exact ⟨q,hq⟩
  obtain ⟨q,hq,_⟩ := differentReady w m eq
  exact ⟨q,hq⟩

#print axioms equalReady
#print axioms differentReady
#print axioms buildReady

end ForestLine
