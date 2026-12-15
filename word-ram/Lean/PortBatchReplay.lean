import PortPeelPlan

/-!
After the last pivot an empty queue alone does not identify the original
labels. Retain the two raw words per exchange together with an end-to-start
sentinel. These are recovered even when a rectangular flush has moved
the entire base; the old base only has to bound the sentinel strictly.
-/
namespace PortBatchReplay
open StencilPivotQueue StencilPivotCursor StencilPort
open RollCode (Tape)
open TensorBlocks (Table)

variable {F : Type} {t : Table} {N D p L : Nat} {xs : Pairs} {x y : Tape F}

structure Replay (t : Table) (N D p L : Nat) (xs : Pairs) (y : Tape F) : Prop where
  length : xs.length=L
  low : key D N+2≤p+3*L
  high : p+5*L<y.ix (header t+1)
  cursor : y.ix (key D N)=p+5*L
  stop : y.ix (key D N+1)=p+5*L
  start : y.ix (p+5*L)=p+3*L
  data : words y (p+3*L) xs

theorem recover (queue : Queue t N D x xs) (stable : Stable t N D x y)
    (done : Queue t N D y []) (length : xs.length=L)
    (pos : x.ix (key D N)=p+3*L) (sentinel : x.ix (p+5*L)=p+3*L)
    (fits : p+5*L<x.ix (header t+1)) : Replay t N D p L xs y := by
  have start := queue.base
  have endAt := queue.stop
  have last := done.stop
  have preserved := stable.free _ (show key D N<key D N+1 by omega) queue.low
  have pointer := stable.free (p+5*L) (by omega) fits
  have high := stable.base
  have wordsOK := queue.data
  rw [pos] at wordsOK
  have copied := copy (y:=y) wordsOK (fun _ _ _ => stable.free _ (by omega) (by omega))
  simp only [List.length_nil] at last
  exact ⟨length,by omega,by omega,by omega,by omega,pointer.trans sentinel,copied⟩

theorem Replay.indirect (h : Replay t N D p L xs y) :
    words y (y.ix (y.ix (key D N+1))) xs ∧
      y.ix (y.ix (key D N+1))+2*xs.length=y.ix (key D N+1) := by
  rw [h.stop,h.start,h.length]
  exact ⟨h.data,by omega⟩

#print axioms recover
#print axioms Replay.indirect
end PortBatchReplay
