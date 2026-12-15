import ForestArc

/-!
From the actual ParityEncounter.run merge branch to the rescan
invariant. The input is entirely arbitrary over the repository's
field and price types. The result is a mathematical state, not a
compiled selector of an instruction trace.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGrowth
  ParityGrowthSolve ParityGrowthFork ParityGrowthLift ParitySenderTrack
  ParityPricePlain ForestChain ForestTransport

open Classical in
noncomputable def mask (A : Nat → Prop) (x : Nat) : Bool := decide (A (x/2))

theorem inside {A : Nat → Prop} {x : Nat} (h : A (x/2)) : mask A x = true := by
  simp [mask,h]

theorem outside {A : Nat → Prop} {x : Nat} (h : ¬A (x/2)) : mask A x = false := by
  simp [mask,h]

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  (w : Certificate u sc t z)

abbrev old (w : Certificate u sc t z) := ForestPlain.forest w.law

abbrev Axis (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  ForestPlain.Sender u t.B z.h z.forest

def axis (v : Axis u t z) := v.val

/-- The line IDs removed, the point list of the new unit, the
exterior parent and the deleted gate. A normal pivot has a *real*
nonzero matrix entry; the source case has no pivot. -/
structure Post (w : Certificate u sc t z) where
  lines : Nat → Prop
  reached : ∀ k, lines k → k ∈ ids u ∧ (source t.B k = true ∨ z.forest.parent k ≠ none)
  node : Node Nat (ids u) lines
  parent : Option (Axis u t z)
  gate : Option Nat
  pivot : (parent = none ∧ gate = none) ∨
    ∃ r g, parent = some r ∧ gate = some g ∧ ¬lines (r.val/2) ∧ lines (g/2) ∧
      ParityNonzero.edge t.M t.B t.N r.val g
  exactLive : ∀ x, node.live x ↔ lines (x/2) ∧ gate ≠ some x
  edit : Edit (old w) axis node lines parent
  price : node.Price sc z.h (Edit.base z.h axis (-z.time.aux) parent)
  ends : Ends (s:=old w) node (parent.map axis) z.x z.y
  tight : z.h z.x + z.h z.y = 0

#print axioms inside
#print axioms outside

namespace Post
variable {w}

noncomputable def forest (q : Post w) := q.edit.install

abbrev point (q : Post w) := Edit.Point (old w) q.node q.lines

def address (q : Post w) : q.point → Nat := Edit.addr axis

theorem watch (q : Post w) : Watch q.forest q.address (mask q.lines) z.x z.y
    (q.parent.map axis) sc z.h (-z.time.aux) :=
  Watch.start q.edit (ForestPlain.steps w.law w.form) q.price q.ends q.tight
    (fun x hx => inside ((q.exactLive x).mp hx).1)

theorem previous (q : Post w) (v : Axis u t z) :
    q.address (q.edit.lift v) = v.val := q.edit.address v

theorem unique (q : Post w) {x y : q.point}
    (eq : (z.h (q.address x)).aux = (z.h (q.address y)).aux) : x = y :=
  q.watch.distinct eq

theorem noSource (q : Post w) (root : q.parent = none) {x y : q.point}
    (xy : q.forest.unit x ≠ q.forest.unit y) :
    z.h (q.address x) + z.h (q.address y) ≠ 0 :=
  q.watch.source (by rw [root]; rfl) xy
#print axioms watch
#print axioms previous
#print axioms unique
#print axioms noSource

end Post

variable {i j : Nat} {A : Nat → Prop} {a : Segment Nat (ids u) (coeff t.B) A}
  (m : Meeting u sc t z i j A a)

theorem separate (A : Nat → Prop) (k : Nat) (no : ¬A k) : Apart ((old w).owns k) A := by
  intro l hl al
  change l = k ∧ _ at hl
  exact no (hl.1 ▸ al)

include m w in
theorem active (k : Nat) (hk : A k) : k ∈ ids u ∧ z.forest.parent k ≠ none := by
  have pos := m.above k hk
  have np : z.forest.parent k ≠ none := by
    intro hp
    simp [ForestPlain.level,hp] at pos
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp np
  exact ⟨(w.law.ok k r hr).1,np⟩

include m in
theorem equal (eq : i = j) : Nonempty (Post w) := by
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
  refine ⟨A,fun k hk => (active w m k hk).imp_right Or.inr,a.close,some r,some a.b.last,.inr ⟨r,_,rfl,rfl,out,gate,m.edge⟩,
    ?_,e,a.closePrice m.pay m.entry m.exit,?_,m.tight⟩
  · intro x
    change a.point x ∧ x ≠ a.b.last ↔ A (x/2) ∧ some a.b.last ≠ some x
    rw [m.point]
    simp [ne_comm]
  rcases first with fx|fx <;> rcases second with fy|fy
  · exact .inl ⟨fx,fy⟩
  · exact .inr (.inl ⟨fx,by rw [fy]; rfl⟩)
  · exact .inr (.inr ⟨fy,by rw [fx]; rfl⟩)
  exact (m.distinct (by rw [fx,fy])).elim

include m in
theorem different (ne : i ≠ j) : Nonempty (Post w) := by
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
  refine ⟨B,?_,y,none,none,.inl ⟨rfl,rfl⟩,?_,e,
    n.forkPrice a ca dis i j hc hd ne (rootPrice w hk src) m.pay m.entry m.exit,
    .inl ⟨both _ (.inl rfl),both _ (.inr rfl)⟩,m.tight⟩
  · rintro k (e|ek)
    · rw [e]; exact ⟨hk,.inl src⟩
    exact (active w m k ek).imp_right Or.inr
  intro x
  simp [vis x]

theorem build (v : ParityPriceEvent.Valid u sc t) (common : ParityRaw.common u z) :
    Nonempty (Post w) := by
  obtain ⟨i,j,A,a,m⟩ := extract w v common
  by_cases eq : i = j
  · exact equal w m eq
  exact different w m eq

theorem fromInput (run : ParityEncounter.run u sc = .merge t z) :
    ∃ cert : Certificate u sc t z, Nonempty (Post cert) := by
  have q := ParityEncounter.progress u sc
  rw [run] at q
  exact ⟨q.1.2.2.2,build q.1.2.2.2 q.1.1 q.2⟩
#print axioms separate
#print axioms active
#print axioms equal
#print axioms different
#print axioms build
#print axioms fromInput

end ForestLine
