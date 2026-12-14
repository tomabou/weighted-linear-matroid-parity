import PortWorldPump
import PortLaneTaggedStepGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortWorld
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)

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


def Interior (L : Nat) (y z : Ctrl F P) : Prop :=
  ∀ i, L≤i → i<y.index 87 → z.index i=y.index i ∧ z.value i=y.value i

theorem Dock.pumpGap (h : Dock prior m bank old y)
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
        (e.1.map (fun i=>(deadline y (speaker prior r) i (mode prior r),laneAt prior r)))).1 ∧
      Interior (m+4*H) y z := by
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
    PortLaneTaggedStepAll.runGap (sc:=D.sc) (u:=D.u) c root fresh protect
  refine ⟨z,b,run.mono (by omega),by omega,h.afterAdvance slot d (fun i p => stable i (by omega)) same a,
    ⟨PortLaneHeaders.next h.headers c.stored d,
      PortLaneDirectory.next h.dir c.stored d img,g,Nat.le_trans h.progress (Nat.le_add_right _ _),
      next⟩,?_,?_⟩
  · rw [d.heap,sender,slot]
    rfl
  intro i lo hi
  have := h.lane r
  exact ⟨stable i (by omega),d.weights i (by omega) (by omega) (by omega) (by omega) (by omega)⟩


#print axioms Dock.pumpGap

end PortWorld
