import StencilPivotBuild
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The caller can reserve the first word K = D+9N in the free index gap
for a mutable stream cursor. Updating this word does not disturb any
of the handle, owner, descriptor, cache or skip-link addresses, even
when the cache and V have swapped sides after a reset.
-/
namespace StencilPivotCursor
open Lean.Grind StencilPort StencilRelink StencilDirectory StencilIndexState
  StencilIndexLive StencilQuiet
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} {x y z : Tape F} {t : Table} {D N w J : Nat} {p : Layout}

def key (D N : Nat) := D+N*9

structure Stable (t : Table) (N D : Nat) (x y : Tape F) : Prop where
  free : ∀ i, key D N<i → i<x.ix (header t+1) → y.ix i=x.ix i
  base : x.ix (header t+1)≤y.ix (header t+1)
  field : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+1) → y.mem i=x.mem i

theorem Stable.refl (t : Table) (N D : Nat) (x : Tape F) : Stable t N D x x :=
  ⟨fun _ _ _ => rfl,Nat.le_refl _,fun _ _ _ => rfl⟩

theorem Stable.frame (h : StencilRelink.Frame t N D x y) : Stable t N D x y :=
  ⟨fun _ l u => h.free _ (Nat.le_of_lt l) u,h.base,h.keep⟩

theorem Stable.trans (a : Stable t N D x y) (b : Stable t N D y z) : Stable t N D x z :=
  ⟨fun _ l u => (b.free _ l (Nat.lt_of_lt_of_le u a.base)).trans (a.free _ l u),
    Nat.le_trans a.base b.base,
    fun _ l u => (b.field _ l (Nat.lt_of_lt_of_le u a.base)).trans (a.field _ l u)⟩

theorem avoid (d : Built p x) (lo : p.D+p.N*9≤J) (a : J<p.A) (v : J<p.V) (c : J<p.C)
    (f : ∀ k, k≠J → y.ix k=x.ix k) : Built p y := by
  refine ⟨d.loD,d.loL,d.loR,d.loC,d.loU,d.loV,d.loA,d.loLeft,d.loRight,?_,?_,?_⟩
  · intro i hi
    have h := d.nodes i hi
    have endAt : desc p i+8<J := by unfold desc;omega
    exact ⟨(f _ (by omega)).trans h.u,(f _ (by omega)).trans h.lc,
      (f _ (by omega)).trans h.base,(f _ (by omega)).trans h.lp,
      (f _ (by omega)).trans h.rc,(f _ (by omega)).trans h.v,
      (f _ (by omega)).trans h.rp,(f _ (by omega)).trans h.quotient,
      (f _ (by omega)).trans h.remainder,(f _ (by omega)).trans h.cache⟩
  · intro k hk;exact (f _ (by omega)).trans (d.base k hk)
  intro k hk;exact (f _ (by omega)).trans (d.vertical k hk)

variable [Field F] {s : Store F}

theorem floor (b : Buffer t s N w D x) : 27≤key D N := by
  have := StencilQuiet.low t
  have := b.ptr
  have := b.live.rptr
  unfold key;omega

theorem update (b : Buffer t s N w D x) (a : key D N<x.ix (header t+1)) (ptr : Nat) :
    Buffer t s N w D (setI x (key D N) ptr) ∧ Stable t N D x (setI x (key D N) ptr) := by
  let y := setI x (key D N) ptr
  have f (k : Nat) (h : k≠key D N) : y.ix k=x.ix k := if_neg h
  have l := b.live
  have hdr := StencilQuiet.low t
  have labels := b.directory.labels.1
  have apart := l.apart
  have d := b.ptr
  have lo : D≤key D N := Nat.le_add_right D _
  have hn := Nat.lt_of_lt_of_le l.positive l.narrow
  have h : StencilIndexLive.Kept t N x y :=
    ⟨fun _ g => f _ (by unfold keptAt at g;omega),fun _ _ => rfl⟩
  have base := l.order.base
  have left := l.order.left
  have right := l.order.right
  have rank := l.order.factors
  have cache := (l.rightCoeff 0 hn).2.1
  have label : Labeled t N D y :=
    ⟨by rw [f _ (by omega)];exact labels,fun _ hi => (f _ (by omega)).trans (b.directory.labels.2 _ hi)⟩
  have built : Built (layout t N w D y) y := by
    rw [h.layoutEq]
    exact avoid (J:=key D N) b.directory.built (Nat.le_refl _) a
      (by simp only [layout];omega) (by simp only [layout];omega) f
  exact ⟨⟨h.live l,⟨h.eligible b.directory.eligible,label,built⟩,by rw [f _ (by omega)];exact d,b.small⟩,
    fun _ l _ => f _ (by omega),Nat.le_of_eq (f _ (by omega)).symm,fun _ _ _ => rfl⟩

#print axioms avoid
#print axioms update
end StencilPivotCursor
