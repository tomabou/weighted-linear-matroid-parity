import StencilRead
import StencilTickRead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Directory liveness. The active owner banks sit below D; 9N descriptor
words fit below the field base A. The other index links are aligned
with A, V and the one-row cache C. The link regions are disjoint whether
the cache precedes V (compact input) or follows V (after a reset).
-/
namespace StencilIndexState
open Lean.Grind StencilDirectory StencilRankLayout StencilPort StencilTickRead
open RollCode (Tape)
open TensorBlocks (Table)
variable {F : Type} {x y : Tape F} {N w D i j : Nat} {t : Table} {p : Layout}

def Eligible (t : Table) (N w D : Nat) (x : Tape F) :=
  x.ix (header t+5)+N≤D ∧ D+N*9≤x.ix (header t+1) ∧ Apart t N w x

def Labeled (t : Table) (N D : Nat) (x : Tape F) :=
  header t+8+N≤x.ix (header t+4) ∧
    ∀ i, i<N → x.ix (header t+8+i)=D+i*9

theorem kept (h : Eligible t N w D x) (r : Effect t N w j x y) : Eligible t N w D y :=
  ⟨by rw [r.owners.2];exact h.1,Nat.le_trans h.2.1 r.base,directory r h.2.2⟩

theorem manual (h : Eligible t N w D x) (r : Stay t N x y) (fresh : After t N w y) :
    Eligible t N w D y :=
  ⟨by rw [r.owners.2];exact h.1,Nat.le_trans h.2.1 r.base,Or.inr fresh⟩

def Stable (x y : Tape F) := ∀ k, k<7 ∨ 22≤k → y.ix k=x.ix k

theorem sameLayout (r : Stable x y) :
    layout t N w D y=layout t N w D x := by
  have := (headroom t).1
  simp only [layout]
  congr 1 <;> apply r <;> omega

theorem sameEligible (h : Eligible t N w D x) (r : Stable x y) : Eligible t N w D y := by
  have := (headroom t).1
  unfold Eligible Apart After
  rw [r _ (by omega),r _ (by omega),r _ (by omega),r _ (by omega)]
  exact h

theorem sameLabels (h : Labeled t N D x) (r : Stable x y) : Labeled t N D y := by
  have := (headroom t).1
  exact ⟨by rw [r _ (by omega)];exact h.1,fun i hi => (r _ (by omega)).trans (h.2 i hi)⟩

theorem persist (d : Built p x) (r : Stable x y) : Built p y := by
  have := d.loD
  have := d.loA
  have := d.loC
  have := d.loV
  refine ⟨d.loD,d.loL,d.loR,d.loC,d.loU,d.loV,d.loA,d.loLeft,d.loRight,?_,?_,?_⟩
  · intro i hi
    have h := d.nodes i hi
    have lo : 22≤desc p i := by unfold desc;omega
    exact ⟨(r _ (by omega)).trans h.u,(r _ (by omega)).trans h.lc,
      (r _ (by omega)).trans h.base,(r _ (by omega)).trans h.lp,
      (r _ (by omega)).trans h.rc,(r _ (by omega)).trans h.v,
      (r _ (by omega)).trans h.rp,(r _ (by omega)).trans h.quotient,
      (r _ (by omega)).trans h.remainder,(r _ (by omega)).trans h.cache⟩
  · intro k hk;exact (r _ (by omega)).trans (d.base k hk)
  intro k hk;exact (r _ (by omega)).trans (d.vertical k hk)

theorem sameBuilt (d : Built (layout t N w D x) x) (r : Stable x y) :
    Built (layout t N w D y) y := by
  rw [sameLayout r]
  exact persist d r

structure Indexed (t : Table) (N w D : Nat) (x : Tape F) : Prop where
  eligible : Eligible t N w D x
  labels : Labeled t N D x
  built : Built (layout t N w D x) x

theorem Indexed.keep (s : Indexed t N w D x) (r : Stable x y) :
    Indexed t N w D y :=
  ⟨sameEligible s.eligible r,sameLabels s.labels r,sameBuilt s.built r⟩

theorem noReset (s : Indexed t N w D x) (r : Effect t N w 0 x y) :
    Indexed t N w D y :=
  s.keep (fun i h => (r.unchanged rfl).fixed i (by omega))

#print axioms sameBuilt
#print axioms noReset
#print axioms kept
end StencilIndexState
