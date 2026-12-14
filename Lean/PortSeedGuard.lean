import PortSeedSource
import PortLanePrefixSeal
import PortLaneHeaders

/-! Guarded provenance for the raw cursor bank and integer metadata. -/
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
open PortRecordBank (top start)
open PortIndexFootprint (Safe)

def clone (_prior : PortRosterBootPC.Ready t price D x) := x.index 2+512*D.N
def frame (prior : PortRosterBootPC.Ready t price D x) (i : Nat) :=
  128≤i ∧ (i<(zone prior).R ∨ clone prior≤i)
def mode (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) := (pick prior r).direct
def side (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) := (pick prior r).row
def path (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) :=
  spine (zone prior).D (zone prior).R 1 r
def names (prior : PortRosterBootPC.Ready t price D x) (_ : Way prior) := (lifted prior).g.block
def forbidden (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) :=
  names prior r (speaker prior r)

variable {m : Nat}

theorem cloneBound (r : Way prior) :
    (zone prior).R≤(zone prior).Q ∧ (zone prior).Q≤laneAt prior r ∧
    laneAt prior r+5<clone prior := by
  have n := D.positive
  have o : ord r<2^((zone prior).d+1) := PortRecordRoute.small r
  rw [Nat.pow_succ] at o
  have a : (zone prior).Q+12*2^(zone prior).d≤x.index 2+30*D.N := Filled.space n
  have b : (zone prior).R≤(zone prior).Q := Nat.le_add_right _ _
  unfold laneAt clone
  rw [recordEq]
  exact ⟨b,Nat.le_add_right _ _,by omega⟩

theorem headerLow (prior : PortRosterBootPC.Ready t price D x) :
    128≤(zone prior).R := by
  have := D.positive
  change 128≤floor D.u.n (x.index 2)
  unfold floor;omega


theorem Padded.rootSafe (h : Padded prior y trees)
    (guard : ∀ i,100≤i → i<128 → y.index i=1)
    (r : Way prior) (late : clone prior≤m) :
    PortIndexFootprint.Safe (frame prior) m (names prior r) y.index (rootTree prior trees r)
      (y.index (laneAt prior r+4)) := by
  have high := (cloneBound r).2.2
  rw [(h.atRoute r).tailWord,rootTree,pending]
  by_cases live : ord r<(queue prior).length
  · rw [ite_eq_left live,ite_eq_left live]
    let b := h.heap.bank (pick prior r).direct (!(pick prior r).row)
    have lo : top (start (x.index 2) D.u.n (pick prior r).direct (!(pick prior r).row)) D.u.n-4≤
        (zone prior).R := by
      change _ ≤floor D.u.n (x.index 2)
      cases (pick prior r).direct <;> cases (pick prior r).row <;> simp [top,start,floor] <;> omega
    have ok : ∀ i∈items (trees (pick prior r).direct (!(pick prior r).row)),128≤i := by
      intro i q
      refine (h.inverted (i:=i) ?_).1
      apply h.rootMem r
      rwa [rootTree,ite_eq_left live]
    have e := PortLanePrefixSeal.bank (freshBase:=clone prior) b.live guard ok lo
    have l := (cloneBound r).1
    have c := (cloneBound r).2.1
    exact e.transport (by omega) (fun _ _ _ _=>rfl) (fun _=>id)
  rw [ite_eq_right live,ite_eq_right live]
  exact .nil

#print axioms cloneBound
#print axioms headerLow
#print axioms Padded.rootSafe

end PortSeedPair
