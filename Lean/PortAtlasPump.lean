import PortAtlasDock

/-! First head extraction and actual tournament path update for one clipped lane. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)

open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)

variable {m a : Nat} {r : Way prior} {bank : Way prior → Tree Nat Nat}
    {old : Way prior → Option Nat} {l : Nat}

structure Hold (L H : Nat) (y z : Ctrl F P) : Prop where
  keep : ∀ i,i<50 ∨ 101≤i ∧ i<L ∨ y.index 87+2*H≤i → z.index i=y.index i
  val : ∀ i,16≤i → i<L → z.value i=y.value i
  field : z.field=y.field
  res : z.result=y.result
  stack : z.index 87=y.index 87

theorem Hold.trans {L H : Nat} {u : Ctrl F P} (h : Hold L H y z) (g : Hold L H z u) :
    Hold L H y u :=
  ⟨fun i a=>(g.keep _ (by rw [h.stack];exact a)).trans (h.keep _ a),
    fun i a b=>(g.val i a b).trans (h.val i a b),g.field.trans h.field,
    g.res.trans h.res,g.stack.trans h.stack⟩

theorem Dock.afterEdit (h : Dock prior m bank old y) (slot : y.index 101=laneAt prior r)
    (e : Edited y z m l) {H : Nat} (le : l≤H)
    (room : m≤y.index 87) : Hold (zone prior).R H y z := by
  have l₁ := h.lane r
  have l₂ := cloneBound r
  have l₃ := headerLow prior
  refine ⟨fun i k=>e.keep _ (by omega) (by omega),fun i h _=>e.val _ (by omega)
    (by omega) (by omega),e.field,e.res,e.floor⟩

theorem Dock.afterAdvance (h : Dock prior m bank old y) (slot : y.index 101=laneAt prior r)
    (s : Done y z (zone prior).heap r (bank r) (names prior r)
      m (forbidden prior r) 100 101 (mode prior r))
    (stable : ∀ i,i<50 ∨ y.index 87+2*depth (bank r)≤i → z.index i=y.index i)
    (same : z.index 87=y.index 87) {H : Nat} (a : depth (bank r)≤H) :
    Hold (zone prior).R H y z := by
  have l₁ := h.lane r
  have l₂ := cloneBound r
  refine ⟨?_,fun i h k=>s.weights _ (by omega) (by omega) (by omega) (by omega)
    (by omega),s.field,s.result,same⟩
  intro i g
  rcases g with lo|mid|up
  · exact stable _ (.inl lo)
  · exact s.lower i (by omega) (by omega) (fun p=>by have := h.coldCells i p;omega)
      (by omega) (by omega)
  exact stable _ (.inr (by omega))

def popAt (prior : Request t price D x) (r : Way prior) (tree : Tree Nat Nat) :=
  extract (names prior r) (forbidden prior r) tree

def update {A : Type} (r : Way prior) (a : A) (old : Way prior → A) :=
  fun q => if q=r then a else old q

theorem Dock.pump (h : Dock prior m bank old y)
    (slot : y.index 101=laneAt prior r)
    (sender : y.index 100=speaker prior r) (real : 128≤speaker prior r)
    (tag : y.index (speaker prior r)=forbidden prior r+1)
    (ok : Good (names prior r) (bank r)) {H : Nat}
    (a : depth (bank r)≤H) (room : m+4*H≤y.index 87) :
    let e := popAt prior r (bank r)
    ∃ z b, Runs D.sc D.u (PortLaneTaggedStep.program 100 101) y z
        (80*H+28*(zone prior).depth+73) ∧ b≤4*H ∧
      Hold (zone prior).R H y z ∧
      Dock prior (m+b) (replaceAt bank r e.2) (update (prior:=prior) r e.1 old) z ∧
      (zone prior).heap.state z=(((zone prior).heap.state y).set r
        (e.1.map (fun i=>(deadline y (speaker prior r) i (mode prior r),laneAt prior r)))).1 := by
  intro e
  have c := h.ready slot sender real tag ok (by omega)
  have safe := h.dir.cursor r
  have root : PortIndexFootprint.Safe (frame prior) m (names prior r) y.index (bank r)
      (y.index (y.index 101+4)) := by rw [slot];exact safe
  have fresh (i) (k : m≤i) (_ : i<m+4*depth (bank r)) : frame prior i :=
    ⟨by have := h.lane r;omega,.inr (Nat.le_trans h.progress k)⟩
  have protect (i) (w : frame prior i) :
      i∉(zone prior).heap.cells ∧ i≠y.index 101+3 ∧ i≠y.index 101+4 := by
    rw [slot]
    exact ⟨(h.dir.clean i w).1,(h.dir.clean i w).2 r⟩
  obtain ⟨z,run,d,g,⟨b,k,next,img⟩,stable,same⟩ :=
    PortLaneTaggedStepAll.run (sc:=D.sc) (u:=D.u) c root fresh protect
  refine ⟨z,b,run.mono (by omega),by omega,h.afterAdvance slot d stable same a,
    ⟨PortLaneHeaders.next h.headers c.stored d,
      PortLaneDirectory.next h.dir c.stored d img,g,Nat.le_trans h.progress (Nat.le_add_right _ _),
      next⟩,?_⟩
  rw [d.heap,sender,slot]
  rfl

#print axioms Hold.trans
#print axioms Dock.afterEdit
#print axioms Dock.afterAdvance
#print axioms Dock.pump

end PortAtlas

