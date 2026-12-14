import PortLaneSceneBill
import PortLaneStencilWide

/-! The compiled scan sets its own status words. Existing heap/cache,
matrix, signed prices and endpoint tags are transported unchanged. -/
namespace PortLaneSceneStart
open Lean.Grind PortChart ParityCode ParityMachine PortDeadlineTree PortLaneHeads
open PortDeadlineModel (HeapLayout)
open TensorBlocks (Table)
open FiveStore (Store)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P}
  {tab : Table} {u : Input F P} {s : Store F} {N w D : Nat}
  {l : HeapLayout d} {origin x : Ctrl F P}

structure Warm (a : PortLaneScene.Config tab u s N w D l origin)
    (es : List (Entry (Lex P) × (Nat×Nat))) (x : Ctrl F P) : Prop where
  data : ∃ (alloc : Nat) (rows : Lanes (Lex P) (Nat×Nat) d)
    (trees : Route d → Tree Nat Nat) (old : Route d → Option Nat),
    PortLaneBook.Book l a.base alloc rows trees a.names a.forbid old (PortLaneScene.fee a) (PortLaneScene.edge a) a.foot x ∧
    PortLaneHeaders.Headers l a.base a.border a.stop alloc a.send a.mode a.row old a.jobs x ∧
    PortLaneLiveRows.Model old a.names a.forbid trees (PortLaneScene.pointer a) ∧
    PortLaneOrder.ordered rows=es ∧ x.index 60=alloc ∧ a.low≤alloc ∧ a.cloneFloor≤alloc ∧
    alloc+4*a.levels*es.length≤a.scratch ∧ (∀ r, depth (trees r)≤a.levels)
  spatial : PortScanArena.Protected tab u a.low origin x
  stable : ∀ i, 128≤i → i<a.low → x.index i=origin.index i
  live : StencilRankLayout.Live tab s N w (PortLaneRAMRead.tape x)
  indexed : StencilIndexState.Indexed tab N w D (PortLaneRAMRead.tape x)
  sender : ∀ r, PortLaneScene.pointer a r (a.send r) ∧ origin.index (a.send r)=a.forbid r+1
  floor : x.index 87=a.scratch
  root : x.index 102=l.root

theorem ready {a : PortLaneScene.Config tab u s N w D l origin}
    {es : List (Entry (Lex P) × (Nat×Nat))} (b : Warm a es x) :
    PortLaneScene.State a es (after sc x PortLaneScanRun.initialise) := by
  let y := after sc x PortLaneScanRun.initialise
  have saved (i : Nat) (ok : i<50 ∨ 128≤i) : y.index i=x.index i :=
    PortLaneScanRun.initFrame i (by unfold PortLaneScanRun.flag;omega)
      (by unfold PortLaneScanRun.stopFlag;omega)
  have base : PortScanArena.Protected tab u a.low x y :=
    ⟨fun i ok _ _ => saved i (by have := a.width;omega),fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩
  have headWide := a.width
  obtain ⟨hi,lo⟩ := a.beforeBanks (StencilPort.header tab+6) (.inr (by omega))
  have cache : 128≤x.index (StencilPort.header tab+6) := by
    rw [b.spatial.idx _ (.inr (.inr (by omega))) hi (.inl lo)]
    exact a.cache
  have wide : PortLaneStencilWide.Outside 128 (PortLaneRAMRead.tape x) (PortLaneRAMRead.tape y) :=
    ⟨fun i hi => saved i (by omega),rfl⟩
  obtain ⟨alloc,rows,trees,old,book,h,models,order,allot,start,fresh,space,deep⟩ := b.data
  have baseHi : 128≤a.base := Nat.le_trans a.top (Nat.le_trans h.borderLo h.arena)
  have nextBook := PortLaneBook.transport book
    (fun i m => saved i (.inr (Nat.le_trans (Nat.le_max_left _ _) (a.heap i m))))
    (fun q => saved _ (.inr (by have := (PortLaneLayout.interval a.base q).1;omega)))
    (fun i h => saved i (.inr (a.clean i h))) rfl
  have nextHdr := PortLaneHeaders.transport h (fun i lo => saved i (.inr (by have := a.top;omega)))
  exact ⟨⟨alloc,rows,trees,old,nextBook,nextHdr,models,order,
      (PortLaneScanRun.initFrame 60 (by decide) (by decide)).trans allot,start,fresh,space,deep⟩,
    b.spatial.trans base,(fun i hi lo => (saved i (.inr hi)).trans (b.stable i hi lo)),
    (PortLaneStencilWide.kept wide a.width b.live).live b.live,
    PortLaneStencilWide.indexed wide a.width b.live b.indexed cache,b.sender,
    (PortLaneScanRun.initFrame 87 (by decide) (by decide)).trans b.floor,
    (PortLaneScanRun.initFrame 102 (by decide) (by decide)).trans b.root,rfl,rfl⟩

#print axioms ready
end PortLaneSceneStart
