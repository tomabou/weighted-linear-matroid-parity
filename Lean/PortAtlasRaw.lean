import PortLaneHeaders
import PortLanePrefixSeal
import PortAtlasGuard

/-! Actual live directory, cache and immutable header invariants prior to the first strict cut. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortSeedPair (Cache)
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
open PortRecordBank (top start)
open PortRecordArena (emptyState)
variable {m : Nat}

abbrev Heads (prior : Request t price D x) (m : Nat)
    (old : Way prior → Option Nat) (y : Ctrl F P) :=
  Headers (zone prior).heap (zone prior).Q (zone prior).D (zone prior).Q m
    (speaker prior) (mode prior) (side prior) old (path prior) y

abbrev TableAt (prior : Request t price D x) (m : Nat)
    (ts : Way prior → Tree Nat Nat) (y : Ctrl F P) :=
  Directory (zone prior).heap (zone prior).Q m ts (names prior) (frame prior) y

theorem Padded.rawHeaders (h : Padded prior y trees) (late : clone prior≤m) :
    Heads prior m (fun _=>none) y := by
  have c : Cache (zone prior) y := h.board.cache
  obtain ⟨lo,b,d,_⟩ := c.sep.levels
  refine ⟨(zone prior).valid,fun i k=>(c.sep.bounds i k).2.2,by omega,d,Nat.le_refl _,
    fun r=>Nat.lt_of_lt_of_le (cloneBound (prior:=prior) r).2.2 late,
    fun r=>(h.atRoute r).leafWord,?_,?_,fun r=>(c.path r).2.1,
    fun r=>(h.atRoute r).senderWord,fun r=>Nat.le_trans (by decide)
      (h.inverted (senderMem prior r)).1,fun r=>(h.atRoute r).modeWord,
    fun r=>(h.atRoute r).nullWord⟩
  · intro r
    rw [show PortLaneLayout.record (zone prior).Q r=laneAt prior r from rfl,(h.atRoute r).descWord]
    exact (c.path r).1
  intro r
  rw [show PortLaneLayout.record (zone prior).Q r=laneAt prior r from rfl,(h.atRoute r).descWord]
  exact (c.path r).2.2

theorem Padded.geometry (h : Padded prior y trees) :
    Geometry (zone prior).heap (zone prior).Q y := by
  have c : Cache (zone prior) y := h.board.cache
  obtain ⟨lo,b,d,_⟩ := c.sep.levels
  refine ⟨by omega,fun r=>.inl (c.empty _ ((zone prior).heap.slot_mem r)),?_⟩
  rw [emptyState _ _ c.empty]
  exact PortDeadlineTree.Tree.empty_valid _

theorem Padded.rawDirectory (h : Padded prior y trees)
    (guard : ∀ i,100≤i → i<128 → y.index i=1) (late : clone prior≤m) :
    TableAt prior m (rootTree prior trees) y := by
  have c : Cache (zone prior) y := h.board.cache
  obtain ⟨lo,b,d,_⟩ := c.sep.levels
  have layer (i) (k : i∈(zone prior).heap.cells) : (zone prior).R≤i ∧ i<(zone prior).Q :=
    ⟨(c.sep.bounds i k).1,Nat.lt_of_lt_of_le (c.sep.bounds i k).2.2.2 d⟩
  refine ⟨h.geometry.high,fun i k=>(layer i k).2,(h.rawHeaders late).endLo,
    fun r=>h.rootSafe guard r late,?_⟩
  intro i e
  unfold frame at e
  constructor
  · intro bad
    have r : Way prior := PortRecordRoute.traceAt _ 0
    obtain ⟨a₁,b₁,c₁⟩ := cloneBound r
    have j := layer _ bad
    omega
  intro r
  change i≠laneAt prior r+3 ∧ i≠laneAt prior r+4
  have a := cloneBound r
  omega

theorem Padded.rawFacts (h : Padded prior y trees) (r : Way prior) :
    Good (names prior r) (rootTree prior trees r) ∧
      depth (rootTree prior trees r)≤FiveScanFast.height (lifted prior) ∧
      (items (rootTree prior trees r)).Pairwise
        (fun i j => (lifted prior).g.h i≤(lifted prior).g.h j) := by
  unfold rootTree
  split
  · let b := h.heap.bank (pick prior r).direct (!(pick prior r).row)
    exact ⟨b.stock.good,b.stock.bound,b.sorted⟩
  exact ⟨trivial,Nat.zero_le _,.nil⟩

#print axioms Padded.rawHeaders
#print axioms Padded.geometry
#print axioms Padded.rawDirectory
#print axioms Padded.rawFacts

end PortAtlas

