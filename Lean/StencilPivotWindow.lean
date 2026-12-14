import StencilPivotCursor
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The index scratch region and the whole free descriptor gap can be
changed simultaneously. No assumption on the number or order of writes. -/
namespace StencilPivotWindow
open Lean.Grind StencilPort StencilRelink StencilDirectory StencilIndexState
  StencilIndexLive StencilPivotCursor
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} {x y : Tape F} {t : Table} {D N w : Nat} {p : Layout}

theorem ceiling (t : Table) : 49≤header t := by
  unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base
  omega

theorem shell (d : Built p x) (v : p.A≤p.V) (c : p.A≤p.C)
    (f : ∀ k, (p.D≤k ∧ k<p.D+p.N*9) ∨ p.A≤k → y.ix k=x.ix k) : Built p y := by
  refine ⟨d.loD,d.loL,d.loR,d.loC,d.loU,d.loV,d.loA,d.loLeft,d.loRight,?_,?_,?_⟩
  · intro i hi
    have h := d.nodes i hi
    have lo : p.D≤desc p i := by unfold desc;omega
    have up : desc p i+8<p.D+p.N*9 := by unfold desc;omega
    exact ⟨(f _ (by omega)).trans h.u,(f _ (by omega)).trans h.lc,
      (f _ (by omega)).trans h.base,(f _ (by omega)).trans h.lp,
      (f _ (by omega)).trans h.rc,(f _ (by omega)).trans h.v,
      (f _ (by omega)).trans h.rp,(f _ (by omega)).trans h.quotient,
      (f _ (by omega)).trans h.remainder,(f _ (by omega)).trans h.cache⟩
  · intro k hk;exact (f _ (by omega)).trans (d.base k hk)
  intro k hk;exact (f _ (by omega)).trans (d.vertical k hk)

variable [Field F] {s : Store F}

theorem bounds (b : Buffer t s N w D x) :
    header t+8≤key D N ∧ key D N≤x.ix (header t+1) := by
  have := b.ptr
  have := b.live.apart
  have := b.directory.labels.1
  have := b.directory.eligible.2.1
  unfold key;omega

theorem keep (b : Buffer t s N w D x)
    (fix : ∀ i, i<7 ∨ i=9 ∨ (header t≤i ∧ i<key D N) ∨ x.ix (header t+1)≤i → y.ix i=x.ix i)
    (mem : ∀ i, 3≤i → y.mem i=x.mem i) : Buffer t s N w D y := by
  have l := b.live
  have hdr := ceiling t
  have labels := b.directory.labels.1
  have apart := l.apart
  have d := b.ptr
  have lo : D≤key D N := Nat.le_add_right D _
  have hn := Nat.lt_of_lt_of_le l.positive l.narrow
  have a := bounds b
  have h : StencilIndexLive.Kept t N x y :=
    ⟨fun _ g => fix _ (by unfold keptAt at g;omega),fun _ _ => mem _ (by omega)⟩
  have base := l.order.base
  have left := l.order.left
  have right := l.order.right
  have rank := l.order.factors
  have cache := (l.rightCoeff 0 hn).2.1
  have label : Labeled t N D y :=
    ⟨by rw [fix _ (by omega)];exact labels,fun _ hi => (fix _ (by omega)).trans (b.directory.labels.2 _ hi)⟩
  have built : Built (layout t N w D y) y := by
    rw [h.layoutEq]
    apply shell b.directory.built
    · simp only [layout];omega
    · simp only [layout];omega
    intro i hi
    apply fix; simp only [layout] at hi; unfold key;omega
  exact ⟨h.live l,⟨h.eligible b.directory.eligible,label,built⟩,
    by rw [fix _ (by omega)];exact d,b.small⟩

#print axioms ceiling
#print axioms bounds
#print axioms keep
end StencilPivotWindow
