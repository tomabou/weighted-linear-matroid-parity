import PortSeedIndex

/-! The materialized state after first-packet publication for lanes [0,k).
Following lanes retain their raw (untrimmed) trees. All cache equalities
are stated against the same untouched endpoint price tape. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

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
open PortScanSort (levels)
open PortLaneColdLaunch (Init)

def tailAt (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (k : Nat) (r : Way prior) :=
  let raw := rootTree prior trees r
  if ord r<k then (firstAt prior r raw).2 else raw

def leadAt (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (k : Nat) (r : Way prior) :=
  if ord r<k then (firstAt prior r (rootTree prior trees r)).1 else none

structure Hot (prior : PortRosterBootPC.Ready t price D x) (trees : Trees)
    (y : Ctrl F P) (k : Nat) (z : Ctrl F P) : Prop where
  dock : Dock prior (z.index 60) (tailAt prior trees k) (leadAt prior trees k) z
  bound : z.index 60≤clone prior+k*(8*levels D.N)
  outer : Outer prior y z
  pointer : z.index 101=(zone prior).Q+6*k
  heap : z.index 102=(zone prior).R
  limit : z.index 105=(zone prior).Q+6*(queue prior).length
  slots : ∀ r : Way prior, ((zone prior).heap.state z).at r =
    (leadAt prior trees k r).map (fun i=>(feeAt prior y r i,laneAt prior r))

abbrev Full (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (y z : Ctrl F P) :=
  Hot prior trees y (queue prior).length z

variable {u : Ctrl F P} {k : Nat} {r : Way prior}

theorem launchHot (h : Init (2*D.N) prior y trees) :
    Hot prior trees y 0 (after D.sc y launchIndices) := by
  let p := h.1
  have e : Dock prior (clone prior) (rootTree prior trees) (fun _=>none) y :=
    ⟨p.rawHeaders (Nat.le_refl _),p.rawDirectory p.markers (Nat.le_refl _),
      p.geometry,Nat.le_refl _,p.floor⟩
  have a := launchRegister D.sc y
  obtain ⟨dock,same⟩ := e.register a
  have d : (after D.sc y launchIndices).index 60=clone prior :=
    (a.keep _ (by decide)).trans p.floor
  refine ⟨?_,by rw [d,Nat.zero_mul];omega,(Outer.start prior y).register a,p.base,p.heap.high,?_,?_⟩
  · rw [d]
    have tails : tailAt prior trees 0=rootTree prior trees := by funext i;simp [tailAt]
    have leads : leadAt prior trees 0=fun _=>none := by funext i;simp [leadAt]
    rw [tails,leads];exact dock
  · change y.index 82=_
    rw [p.stop,cardinal];omega
  intro q
  rw [same,PortRecordArena.emptyState _ _ p.board.cache.empty,PortDeadlineTree.Tree.empty_at]
  simp [leadAt]

#print axioms launchHot

end PortSeedPair
