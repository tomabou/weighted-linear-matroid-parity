import PortLaneStencilFrame

/-! The scan may mutate many cells in its private memory interval. The
stencil remains live because its owner/descriptor words and moving
matrix/vertical/cache links are outside it. -/
namespace PortLaneMatrixFrame
open Lean.Grind StencilIndexState StencilIndexLive StencilRankLayout StencilDirectory
open StencilPort (header)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {tab : Table} {s : Store F}
  {N w D lo hi : Nat}

def Protected (lo hi i : Nat) := i<50 ∨ 100≤i ∧ (i<lo ∨ hi≤i)

theorem below {i : Nat} (h : 100≤i) (l : i<lo) : Protected lo hi i := .inr ⟨h,.inl l⟩
theorem above {i : Nat} (h : 100≤hi) (ge : hi≤i) : Protected lo hi i := .inr ⟨by omega,.inr ge⟩

structure Space (tab : Table) (N w D lo hi : Nat) (x : Tape F) : Prop where
  headerHi : 100≤header tab
  labelEnd : header tab+8+N≤lo
  ownersLeft : x.ix (header tab+4)+N≤lo
  ownersRight : x.ix (header tab+5)+N≤lo
  dirStart : 100≤D
  dirEnd : D+N*9≤lo
  scratch : 100≤hi
  base : hi≤x.ix (header tab+1)
  vertical : hi≤x.ix 3
  cache : 100≤x.ix (header tab+6) ∧
    (x.ix (header tab+6)+N≤lo ∨ hi≤x.ix (header tab+6))

theorem maintain (whereSafe : Space tab N w D lo hi x) (old : Live tab s N w x)
    (idx : Indexed tab N w D x) (keep : ∀ i, Protected lo hi i → y.ix i=x.ix i)
    (mem : ∀ i≥3, y.mem i=x.mem i) :
    Live tab s N w y ∧ Indexed tab N w D y := by
  let p := layout tab N w D x
  have b : Built p x := idx.built
  have head := whereSafe.headerHi
  have total := whereSafe.labelEnd
  have left := old.lptr
  have right := old.rptr
  have leftEnd := whereSafe.ownersLeft
  have rightEnd := whereSafe.ownersRight
  have fx : Kept tab N x y := by
    refine ⟨?_,fun i il => mem i (by have := whereSafe.base; have := whereSafe.scratch; omega)⟩
    intro i inUse
    unfold keptAt at inUse
    rcases inUse with lo | nine | header | ln | rn
    · exact keep i (.inl (by omega))
    · exact keep i (.inl (by omega))
    · exact keep i (below (by omega) (by omega))
    · exact keep i (below (by omega) (by omega))
    · exact keep i (below (by omega) (by omega))
  have labels : Labeled tab N D y := by
    refine ⟨?_,?_⟩
    · rw [keep _ (below (by omega) (by omega))];exact idx.labels.1
    · intro i il; exact (keep _ (below (by omega) (by omega))).trans (idx.labels.2 i il)
  have new : Built p y := by
    refine ⟨b.loD,b.loL,b.loR,b.loC,b.loU,b.loV,b.loA,b.loLeft,b.loRight,?_,?_,?_⟩
    · intro i il
      change i<N at il
      have n := b.nodes i il
      have B (j : Nat) (jl : j<9) : Protected lo hi (desc p i+j) := by
        have d₀ := whereSafe.dirStart
        have d₁ := whereSafe.dirEnd
        unfold desc; change Protected lo hi (D+i*9+j)
        exact below (by omega) (by omega)
      have c : Protected lo hi (p.C+i) := by
        change Protected lo hi (x.ix (header tab+6)+i)
        obtain ⟨q,l|r⟩ := whereSafe.cache
        · exact below (by omega) (by omega)
        · exact above whereSafe.scratch (by omega)
      refine ⟨?_,(keep _ (B 1 (by decide))).trans n.lc,(keep _ (B 2 (by decide))).trans n.base,
        (keep _ (B 3 (by decide))).trans n.lp,(keep _ (B 4 (by decide))).trans n.rc,
        (keep _ (B 5 (by decide))).trans n.v,(keep _ (B 6 (by decide))).trans n.rp,
        (keep _ (B 7 (by decide))).trans n.quotient,(keep _ (B 8 (by decide))).trans n.remainder,
        (keep _ c).trans n.cache⟩
      have z : Protected lo hi (desc p i) := by simpa using B 0 (by decide)
      exact (keep _ z).trans n.u
    · intro j jl
      have m := whereSafe.base
      exact (keep _ (above whereSafe.scratch (by change hi≤x.ix (header tab+1)+j; omega))).trans (b.base j jl)
    · intro j jl
      have m := whereSafe.vertical
      exact (keep _ (above whereSafe.scratch (by change hi≤x.ix 3+j; omega))).trans (b.vertical j jl)
  exact ⟨fx.live old,fx.eligible idx.eligible,labels,fx.layoutEq ▸ new⟩

#print axioms maintain
end PortLaneMatrixFrame
