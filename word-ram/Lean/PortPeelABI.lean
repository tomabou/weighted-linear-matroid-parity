import PeelArray
import StencilPivotQueue
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Stable interface of the physical support peel. Two active label
arrays are the only list data required on input; the order and matching
labels are obtained from the live matrix. Both cursor words are writable.
The exclusive end points at a private sentinel encoding the initial cursor. -/
namespace PortPeelABI
open Lean.Grind PeelArray StencilPort StencilPivotCursor StencilPivotQueue
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
open StencilRelink (Buffer)

variable {F : Type} {t : Table} {N w D p : Nat} {x y z : Tape F} {xs : Pairs}

structure Input (t : Table) (N D p : Nat) (R C : List Nat) (x : Tape F) : Prop where
  low : key D N+2≤p
  room : p+2*N≤x.ix (header t+1)
  first : x.ix 24=p
  middle : x.ix 25=p+R.length
  last : x.ix 26=p+R.length+C.length
  rows : Block x.ix p R
  cols : Block x.ix (p+R.length) C

structure Guard (t : Table) (N D p : Nat) (x y : Tape F) : Prop where
  base : x.ix (header t+1)≤y.ix (header t+1)
  fixed : ∀ i, key D N+2≤i → i<x.ix (header t+1) → i<p ∨ p+2*N≤i → y.ix i=x.ix i
  field : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+1) → y.mem i=x.mem i

theorem Guard.trans (a : Guard t N D p x y) (b : Stable t N D y z) : Guard t N D p x z :=
  ⟨Nat.le_trans a.base b.base,fun i l h q =>
    (b.free _ (by omega) (Nat.lt_of_lt_of_le h a.base)).trans (a.fixed i l h q),
    fun _ l h => (b.field _ l (Nat.lt_of_lt_of_le h a.base)).trans (a.field _ l h)⟩

structure Archive (t : Table) (N D p : Nat) (xs : Pairs) (x : Tape F) : Prop where
  low : key D N+2≤p
  space : p+5*xs.length<x.ix (header t+1)
  endWord : x.ix (key D N+1)=p+5*xs.length
  sentinel : x.ix (p+5*xs.length)=p+3*xs.length
  data : words x (p+3*xs.length) xs

theorem Archive.hold (a : Archive t N D p xs x) (b : Stable t N D x y) :
    Archive t N D p xs y := by
  have := a.low
  have := a.space
  have := b.base
  exact ⟨a.low,by omega,(b.free _ (by omega) (by omega)).trans a.endWord,
    (b.free _ (by omega) (by omega)).trans a.sentinel,
    StencilPivotQueue.copy a.data (fun _ _ _ => b.free _ (by omega) (by omega))⟩

variable [Field F] {s : Store F}

structure Output (t : Table) (s : Store F) (N w D p : Nat) (xs : Pairs)
    (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  queue : Queue t N D y xs
  first : y.ix (key D N)=p+3*xs.length
  archive : Archive t N D p xs y
  guard : Guard t N D p x y

#print axioms Guard.trans
#print axioms Archive.hold
end PortPeelABI
