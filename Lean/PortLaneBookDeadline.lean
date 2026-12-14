import PortLaneProbeOutput
import PortLanePrepareReady

/-! One exact row-probe closure for the whole live lane book. The main
loop can use the same book after a zero result; a nonzero result does
not advance it. No term depends on an independently supplied answer. -/
namespace PortLaneBookDeadline
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortLaneMatrixFrame (Space)
open PortIndexFootprint (Safe)
open StencilIndexState StencilRankLayout
open TensorBlocks (Table)
open FiveStore (Store)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth extract)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
  {N w D : Nat} {tab : Table} {s : Store F}

theorem miss {l : HeapLayout d} {base alloc border stop low high : Nat} {r : Route d}
    {rows : Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    {send : Route d → Nat} {mode row : Route d → Bool} {js : Route d → List Job}
    (b : PortLaneBook.Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (h : PortLaneHeaders.Headers l base border stop alloc send mode row oldHead js x)
    (xReady : PortLaneTaggedStep.Ready 100 101 base alloc border stop (forbid r) l r
      (names r) (trees r) (js r) (mode r) (row r) x)
    (idx : Indexed tab N w D (PortLaneRAMRead.tape x))
    (live : Live tab s N w (PortLaneRAMRead.tape x))
    (wide : 128≤StencilPort.header tab) (cache : 100≤x.index (StencilPort.header tab+6))
    (matrixRoom : N≤64*w*w) (space : Space tab N w D low high (PortLaneRAMRead.tape x))
    (endArena : high≤PortScanArena.limit u.n low) (lowStart : low≤alloc)
    (heapLower : ∀ i∈l.cells, low≤i) (stackRoom : x.index 87+2*depth (trees r)≤high)
    (chosen : x.index 101=x.index 83) (selected : 100≤x.index 83)
    (left : 100≤x.index (x.index 83+2)) (right : 100≤x.index (x.index 83+3))
    (hi : PortLaneRawContact.llabel x<N) (hj : PortLaneRawContact.rlabel x<N)
    (feeExact : ∀ j, (extract (names r) (forbid r) (trees r)).1=some j →
      fee r j=PortIndexPacket.deadline x (x.index 100) j (mode r))
    (root : ∃ old, oldHead r=some old)
    (footHi : ∀ i, foot i → 100≤i)
    (flagBefore : 104<alloc)
    (flagAway : ∀ i∈l.cells, 104<i) (laneAway : 104<x.index 101)
    (clone : ∀ i, alloc≤i → i<alloc+4*depth (trees r) → foot i) :
    let value := if row r then FiveStore.eval s (PortLaneRawContact.llabel x) (PortLaneRawContact.rlabel x)
                else FiveStore.eval s (PortLaneRawContact.rlabel x) (PortLaneRawContact.llabel x)
    ∃ y, Runs sc u (PortLaneProbeStep.program tab 100 101) x y
      (StencilRawRead.cost tab w+80*depth (trees r)+28*d+109) ∧ y.field 1=value ∧
      Live tab s N w (PortLaneRAMRead.tape y) ∧ Indexed tab N w D (PortLaneRAMRead.tape y) ∧
      PortScanArena.Protected tab u low x y ∧
      y.index 102=x.index 102 ∧ y.index 103=x.index 103 ∧ y.index 104=x.index 104 ∧
      y.index 87=x.index 87 ∧ (∀ i, 128≤i → i<low → y.index i=x.index i) ∧
      (value≠0 → l.state y=l.state x ∧ (∀ i≥100,y.index i=x.index i)) ∧
      (value=0 → ∃ shift≤4*depth (trees r), y.index 60=alloc+shift ∧
        let afterTree := (extract (names r) (forbid r) (trees r)).2
        let afterHead := (extract (names r) (forbid r) (trees r)).1
        PortLaneBook.Book l base (alloc+shift) (rows.advance r)
          (PortLaneDirectory.replaceAt trees r afterTree) names forbid
          (fun j => if j=r then afterHead else oldHead j) fee edge foot y ∧
        PortLaneHeaders.Headers l base border stop (alloc+shift) send mode row
          (fun j => if j=r then afterHead else oldHead j) js y) := by
  dsimp only
  have bases := h.arena
  have floors := h.borderLo
  have minBase : 100≤base := by have := h.borderHi;omega
  have recHigh : 100≤x.index 101 := by
    rw [xReady.stored]
    have := (PortLaneLayout.interval base r).1
    omega
  have located : low≤x.index 101 := by
    rw [xReady.stored]
    have := heapLower _ l.root_mem
    have := (h.before _ l.root_mem).2
    have := (PortLaneLayout.interval base r).1
    omega
  obtain ⟨y,trace,cell,missed,hit,steady,kept,indexed,protect,floor,detail⟩ :=
    PortLaneProbeOutput.run (sc:=sc) (u:=u) xReady idx live (by omega) cache matrixRoom chosen selected left right hi hj space wide
      endArena lowStart heapLower located stackRoom
      (by rw [xReady.stored];exact b.dir.cursor r)
      clone (fun i hi => by rw [xReady.stored];exact ⟨(b.dir.clean i hi).1,(b.dir.clean i hi).2 r⟩)
  have flags (i : Nat) (lo : 100≤i) (hi : i≤104) : y.index i=x.index i := by
    exact steady i lo (by omega) (fun seen => by have := flagAway i seen;omega) (by omega) (by omega)
  refine ⟨y,trace,cell,kept,indexed,protect,flags 102 (by decide) (by decide),flags 103 (by decide) (by decide),
    flags 104 (by decide) (by decide),floor,?_,fun nonzero => ⟨(hit nonzero).2.2.1,(hit nonzero).2.2.2⟩,?_⟩
  · intro i lo hi
    exact steady i (by omega) (by omega) (fun m => by have := heapLower i m;omega) (by omega) (by omega)
  ·
    intro zero
    obtain ⟨_,_,shift,hshift,allocY,tail⟩ := missed zero
    obtain ⟨z,ix,prices,actual⟩ := detail zero
    have zaddr : z.index 101=x.index 101 := ix 101 (by decide)
    have zs : z.index 100=x.index 100 := ix 100 (by decide)
    have book : PortLaneBook.Book l base alloc rows trees names forbid oldHead fee edge foot z := by
      apply PortLaneBook.transport b
      · intro i hi;exact ix i (h.before i hi).1
      · intro q; exact ix _ (by have := (PortLaneLayout.interval base q).1;omega)
      · intro i hi
        exact ix i (footHi i hi)
      · exact prices
    have header : PortLaneHeaders.Headers l base border stop alloc send mode row oldHead js z :=
      PortLaneHeaders.transport h (fun i k => ix i (by have := h.borderHi;omega))
    have old : ∃ j, oldHead r=some j := root
    obtain ⟨j,old⟩ := old
    have newFee (i : Nat) (m : (extract (names r) (forbid r) (trees r)).1=some i) :
        fee r i=PortIndexPacket.deadline z (z.index 100) i (mode r) := by
      rw [feeExact i m];simp [PortIndexPacket.deadline,PortIndexPacket.price,zs,prices]
    have cursorTail : Safe foot (alloc+shift) (names r) y.index
        (extract (names r) (forbid r) (trees r)).2 (y.index (z.index 101+4)) := by
      rwa [zaddr]
    exact ⟨shift,hshift,allocY,PortLaneBook.step book (zaddr.trans xReady.stored) old newFee actual cursorTail,
      PortLaneHeaders.next header (zaddr.trans xReady.stored) actual⟩
  
#print axioms miss
end PortLaneBookDeadline
