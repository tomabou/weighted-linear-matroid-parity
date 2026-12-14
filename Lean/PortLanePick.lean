import PortLanePrepareReady
import PortLaneStencilWide

/-! A physical root selection establishes the full first-packet input.
The selected endpoint record and immutable state come from the same
machine state, including the exact left-biased order. -/
namespace PortLanePick
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortLaneOrder (ordered)
open PortLaneRAMRead (tape)
open StencilIndexState StencilRankLayout
open StencilPort (header)
open FiveStore (Store)
open TensorBlocks (Table)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth)
set_option linter.unusedSectionVars false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem pick {l : HeapLayout d} {base border stop alloc root : Nat}
    {rows : Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {old : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    {send : Route d → Nat} {mode row : Route d → Bool} {js : Route d → List Job}
    {N w D : Nat} {tab : Table} {store : Store F}
    (b : PortLaneBook.Book l base alloc rows trees names forbid old fee edge foot x)
    (h : PortLaneHeaders.Headers l base border stop alloc send mode row old js x)
    (tall : 128≤border) (heapHigh : ∀ i∈l.cells, 128≤i) (safe : ∀ i, foot i → 128≤i)
    (lo : 100≤root) (ptr : x.index root=l.root)
    (sent : ∀ r, 128≤send r ∧ x.index (send r)=forbid r+1)
    (allocTrue : x.index 60=alloc) (room : ∀ r, alloc+4*depth (trees r)≤x.index 87)
    (idx : Indexed tab N w D (tape x)) (live : Live tab store N w (tape x))
    (high : 128≤header tab) (cache : 128≤x.index (header tab+6))
    {e : Entry (Lex P) × A} (first : (ordered rows).head?=some e) :
    ∃ r y, PortLaneTail.select rows=some r ∧
      ordered (rows.advance r)=(ordered rows).tail ∧ (rows.column r).head?=some (e.1.1,e.2) ∧
      Runs sc u (PortLaneRoot.program root 100 101) x y 14 ∧
      PortLaneBook.Book l base alloc rows trees names forbid old fee edge foot y ∧
      PortLaneHeaders.Headers l base border stop alloc send mode row old js y ∧
      PortLaneTaggedStep.Ready 100 101 base alloc border stop (forbid r) l r
        (names r) (trees r) (js r) (mode r) (row r) y ∧
      Live tab store N w (tape y) ∧ Indexed tab N w D (tape y) ∧
      y.index 83=record base r ∧ y.index 101=record base r ∧
      (∀ i, i<50 ∨ 128≤i → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧ y.index 65=0 ∧
      y.index 87=x.index 87 ∧ y.index 102=x.index 102 ∧
      y.index 103=x.index 103 ∧ y.index 104=x.index 104 := by
  obtain ⟨r,y,pick,tail,chosen,run,out,lane,source,frame,values,fields,result,zero⟩ :=
    PortLaneBookSelect.selected (sc:=sc) (u:=u) b lo ptr (h.before _ l.root_mem).1 first
  have keep i (large : 128≤i) : y.index i=x.index i := frame i (by simp; omega)
  have pre i (small : i<50) : y.index i=x.index i := frame i (by simp; omega)
  have highBase : 128≤base := Nat.le_trans tall (Nat.le_trans h.borderLo h.arena)
  have bh := PortLaneBook.transport b
    (fun i m => keep i (heapHigh i m))
    (fun q => keep _ (by have := (PortLaneLayout.interval base q).1;omega))
    (fun i hf => keep i (safe i hf)) values
  have hh := PortLaneHeaders.transport h (fun i large => keep i (by omega))
  have sy : y.index 100=send r := source.trans (h.source r)
  have ty : y.index (send r)=forbid r+1 := (keep _ (sent r).1).trans (sent r).2
  have roomY : alloc+4*depth (trees r)≤y.index 87 := by
    rw [frame 87 (by decide)]
    exact room r
  have allocated : y.index 60=alloc := (frame _ (by decide)).trans allocTrue
  have ready := PortLanePrepareReady.ready bh hh lane sy ty allocated roomY (by have := h.endLo r; have := (PortLaneLayout.interval base r).1; omega)
  have wide : PortLaneStencilWide.Outside 128 (tape x) (tape y) :=
    ⟨fun i h => by rcases h with h|h|h <;> first | exact pre i (by omega) | exact keep i h,fields⟩
  exact ⟨r,y,pick,tail,chosen,run,bh,hh,ready,(PortLaneStencilWide.kept wide high live).live live,
    PortLaneStencilWide.indexed wide high live idx cache,out,lane,(fun i t => t.elim (pre i) (keep i)),values,fields,result,zero,frame _ (by decide),frame _ (by decide),frame _ (by decide),frame _ (by decide)⟩

#print axioms pick
end PortLanePick
