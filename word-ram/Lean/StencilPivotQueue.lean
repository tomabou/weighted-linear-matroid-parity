import StencilPivotCursor
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pointer / exclusive end / interleaved raw row-column words. The
mutable pointer is after all descriptor words and remains recoverable
from the surviving owner bank pointer even across automatic resets. -/
namespace StencilPivotQueue
open StencilPivotCursor StencilPort
open StencilRelink (Frame)
open RollCode (Tape)
open TensorBlocks (Table)

abbrev Pairs := List (Nat × Nat)
variable {F : Type} {x y : Tape F} {t : Table} {D N p d r : Nat} {xs : Pairs}

def words (x : Tape F) (p : Nat) : Pairs → Prop
  | [] => True
  | (d,r)::xs => x.ix p=d ∧ x.ix (p+1)=r ∧ words x (p+2) xs

theorem copy (h : words x p xs)
    (eq : ∀ i, p≤i → i<p+2*xs.length → y.ix i=x.ix i) : words y p xs := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons e tail ih =>
    obtain ⟨d,r⟩ := e
    rw [words] at h ⊢
    rw [List.length_cons] at eq
    exact ⟨(eq _ (by omega) (by omega)).trans h.1,(eq _ (by omega) (by omega)).trans h.2.1,
      ih h.2.2 (fun _ _ _ => eq _ (by omega) (by omega))⟩

structure Queue (t : Table) (N D : Nat) (x : Tape F) (xs : Pairs) : Prop where
  base : key D N+2≤x.ix (key D N)
  stop : x.ix (key D N+1)=x.ix (key D N)+2*xs.length
  fits : x.ix (key D N+1)≤x.ix (header t+1)
  data : words x (x.ix (key D N)) xs

theorem Queue.low (q : Queue t N D x xs) : key D N+1<x.ix (header t+1) := by
  have := q.base
  have := q.fits
  have := q.stop
  omega

theorem Queue.hold (q : Queue t N D x xs) (g : Frame t N D x y) : Queue t N D y xs := by
  have lo := q.low
  have base := q.base
  have stop := q.stop
  have fits := q.fits
  have room := g.base
  have h := Stable.frame g
  have a : y.ix (key D N)=x.ix (key D N) := g.free _ (Nat.le_refl _) (by omega)
  have b : y.ix (key D N+1)=x.ix (key D N+1) := h.free _ (by omega) lo
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [a]
  exact copy q.data (fun _ _ _ => h.free _ (by omega) (by omega))

theorem Queue.advance (q : Queue t N D x ((d,r)::xs)) (g : Stable t N D x y)
    (ptr : y.ix (key D N)=x.ix (key D N)+2) : Queue t N D y xs := by
  have base := q.base
  have stop := q.stop
  rw [List.length_cons] at stop
  have fits := q.fits
  have room := g.base
  have b : y.ix (key D N+1)=x.ix (key D N+1) := g.free _ (by omega) q.low
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [ptr]
  exact copy q.data.2.2 (fun _ _ _ => g.free _ (by omega) (by omega))

#print axioms copy
#print axioms Queue.hold
#print axioms Queue.advance
end StencilPivotQueue
