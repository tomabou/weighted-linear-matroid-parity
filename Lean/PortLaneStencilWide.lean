import PortLaneRAMRead

/-! Lane registers are below the materialized stencil's directories.
This is the exact wide-header frame, not a claim that every register
above the old narrow ABI threshold was left untouched. -/
namespace PortLaneStencilWide
open Lean.Grind StencilIndexState StencilIndexLive StencilRankLayout StencilDirectory
open StencilPort (header)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {tab : Table} {s : Store F}
  {N w D fence : Nat}

structure Outside (fence : Nat) (x y : Tape F) : Prop where
  ix : ∀ i, i<7 ∨ i=9 ∨ fence≤i → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem kept (h : Outside fence x y) (head : fence≤header tab) (live : Live tab s N w x) :
    Kept tab N x y := by
  refine ⟨?_,?_,⟩
  · intro i hi
    apply h.ix
    have := live.lptr
    have := live.rptr
    unfold keptAt at hi
    omega
  · intro i _; exact congrFun h.mem i

theorem indexed (h : Outside fence x y) (head : fence≤header tab) (live : Live tab s N w x)
    (idx : Indexed tab N w D x) (cache : fence≤x.ix (header tab+6)) :
    Indexed tab N w D y := by
  let p := layout tab N w D x
  have b : Built p x := idx.built
  have frame := kept h head live
  have left := live.lptr
  have own := live.apart
  have endsDir := idx.eligible.1
  have endsOwner := idx.eligible.2.1
  have hD : fence≤p.D := by dsimp [p,layout]; omega
  have hC : fence≤p.C := cache
  have hA : fence≤p.A := by dsimp [p,layout]; omega
  have hV : fence≤p.V := by
    dsimp [p,layout]
    have b₀ := live.order.base
    have b₁ := live.order.left
    have b₂ := live.order.right
    have b₃ := live.order.factors
    change fence≤x.ix 3
    omega
  have labels : Labeled tab N D y := by
    refine ⟨?_,?_⟩
    · rw [h.ix _ (.inr (.inr (by omega)))]; exact idx.labels.1
    · intro i hi
      exact (h.ix _ (.inr (.inr (by omega)))).trans (idx.labels.2 i hi)
  have new : Built p y := by
    refine ⟨b.loD,b.loL,b.loR,b.loC,b.loU,b.loV,b.loA,b.loLeft,b.loRight,?_,?_,?_⟩
    · intro i hi
      have n := b.nodes i hi
      have hd : fence≤desc p i := by unfold desc;omega
      exact ⟨(h.ix _ (.inr (.inr (by omega)))).trans n.u,
        (h.ix _ (.inr (.inr (by omega)))).trans n.lc,
        (h.ix _ (.inr (.inr (by omega)))).trans n.base,
        (h.ix _ (.inr (.inr (by omega)))).trans n.lp,
        (h.ix _ (.inr (.inr (by omega)))).trans n.rc,
        (h.ix _ (.inr (.inr (by omega)))).trans n.v,
        (h.ix _ (.inr (.inr (by omega)))).trans n.rp,
        (h.ix _ (.inr (.inr (by omega)))).trans n.quotient,
        (h.ix _ (.inr (.inr (by omega)))).trans n.remainder,
        (h.ix _ (.inr (.inr (by omega)))).trans n.cache⟩
    · intro j hj; exact (h.ix _ (.inr (.inr (by omega)))).trans (b.base j hj)
    · intro k hk; exact (h.ix _ (.inr (.inr (by omega)))).trans (b.vertical k hk)
  exact ⟨frame.eligible idx.eligible,labels,frame.layoutEq ▸ new⟩

#print axioms indexed
end PortLaneStencilWide
