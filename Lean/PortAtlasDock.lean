import PortSeedChange
import PortLaneTaggedStepAll
import PortAtlasRaw

/-! One clipping epoch preserves a complete heap, a typed header directory and disjoint persistent trees. -/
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

structure Dock (prior : Request t price D x) (m : Nat)
    (bank : Way prior → Tree Nat Nat) (old : Way prior → Option Nat) (y : Ctrl F P) :
    Prop where
  headers : Heads prior m old y
  dir : TableAt prior m bank y
  layout : Geometry (zone prior).heap (zone prior).Q y
  progress : clone prior≤m
  allocation : y.index 60=m

variable {m a : Nat} {r : Way prior} {bank : Way prior → Tree Nat Nat}
    {old : Way prior → Option Nat} {tree : Tree Nat Nat} {l : Nat}

theorem Dock.left (h : Dock prior m bank old y) :
    128≤(zone prior).R ∧ (zone prior).R≤(zone prior).D ∧ (zone prior).D≤(zone prior).Q := by
  have low := headerLow prior
  exact ⟨low,Nat.le_add_right _ _,h.headers.borderLo⟩

theorem Dock.lane (h : Dock prior m bank old y) (r : Way prior) :
    128≤laneAt prior r ∧ laneAt prior r+5<m := by
  have e := cloneBound r
  have l := headerLow prior
  have a := h.progress
  omega

theorem Dock.coldCells (h : Dock prior m bank old y) :
    ∀ i∈(zone prior).heap.cells,(zone prior).R≤i ∧ i<(zone prior).Q := by
  intro i k
  have u := (h.headers.before _ k).2
  obtain ⟨a,b,_,_,_,_,e⟩ := PortDeadlineHeap.label (zone prior).R (zone prior).depth 1 i (by decide) k
  have tops := h.headers.borderLo
  exact ⟨by omega,by omega⟩

theorem Dock.hotClip (h : Dock prior m bank old y) (slot : y.index 101=laneAt prior r)
    (e : Edited y z m l) (next : z.index 60=m+a)
    (f : PortIndexFootprint.Safe (frame prior) (m+a) (names prior r) z.index tree (PortSeedThreshold.root z)) :
    Dock prior (m+a) (replaceAt bank r tree) old z ∧
      (zone prior).heap.state z=(zone prior).heap.state y := by
  have high := h.left
  have sync : PortSeedThreshold.root z=z.index (laneAt prior r+4) := by rw [PortSeedThreshold.root,e.step,slot]
  rw [sync] at f
  have effect := e.change (base:=(zone prior).Q) (r:=r) slot
  have g := effect.headers (Nat.le_add_right _ a) (by omega) h.headers
  have j := effect.dir (Nat.le_add_right _ a) (by omega) (fun i q=>q.1) h.dir f
  have o := effect.layout (fun i q => Nat.le_trans high.1 (h.coldCells i q).1) h.dir h.layout
  exact ⟨⟨g,j,o.1,Nat.le_trans h.progress (Nat.le_add_right _ _),next⟩,o.2⟩

theorem Dock.ready (h : Dock prior m bank old y)
    (slot : y.index 101=laneAt prior r)
    (sender : y.index 100=speaker prior r) (real : 128≤speaker prior r)
    (tag : y.index (speaker prior r)=forbidden prior r+1)
    (ok : Good (names prior r) (bank r)) (room : m+4*depth (bank r)≤y.index 87) :
    PortLaneTaggedStep.Ready 100 101 (zone prior).Q m (zone prior).D (zone prior).Q
      (forbidden prior r) (zone prior).heap r (names prior r) (bank r)
      (path prior r) (mode prior r) (side prior r) y := by
  have l := h.lane r
  have j := h.headers
  refine ⟨h.layout,slot,?_,by omega,by rw [sender,tag],?_,?_,ok,h.allocation,room,
    by decide,by omega,by decide,by omega,j.well,j.before,j.borderHi,j.borderLo,
    ?_,by omega,?_,?_,?_,j.route r⟩
  · rw [slot,sender];exact (j.source r).symm
  · rw [slot];exact j.flags r
  · rw [slot];exact (h.dir.cursor r).resident
  · rw [slot];exact (cloneBound r).2.1
  · rw [slot];exact j.leaf r
  · rw [slot];exact j.path r
  rw [slot];exact j.sealPath r

#print axioms Dock.left
#print axioms Dock.lane
#print axioms Dock.coldCells
#print axioms Dock.hotClip
#print axioms Dock.ready

end PortAtlas

