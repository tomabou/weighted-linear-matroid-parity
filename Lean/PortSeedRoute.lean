import PortSeedSeal

/-! Every physical leaf, including the padding suffix, has a unique coherent record. -/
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

open PortDeadlineTree (Route)
open PortDeadlineHeap (head)
open PortLaneLayout (record)
open PortRecordRoute (ord)
open PortLaunch.Records (ptr)
open PortRecordArena (Zone)

def queue (prior : PortRosterBootPC.Ready t price D x) :=
  schedule (labelsOf prior true) (labelsOf prior false)

def pickAt (prior : PortRosterBootPC.Ready t price D x) (i : Nat) : Pick :=
  if h : i<(queue prior).length then (queue prior)[i] else ⟨0,decide (i%2=0),true⟩

abbrev Way (prior : PortRosterBootPC.Ready t price D x) := Route (zone prior).depth

def pick (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) : Pick :=
  pickAt prior (ord r)

def laneAt (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) :=
  record (zone prior).Q r

def speaker (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) :=
  ptr (base t D) (pick prior r).label

def pending (prior : PortRosterBootPC.Ready t price D x) (r : Way prior)
    (y : Ctrl F P) :=
  if ord r<(queue prior).length then
    y.index (cell (x.index 2) D.u.n (pick prior r).direct (pick prior r).row)
  else 0

theorem cardinal (prior : PortRosterBootPC.Ready t price D x) :
    (queue prior).length=2*count prior := scheduleSize _ _

set_option linter.unusedSectionVars false in
theorem recordEq {g : Zone} (r : Route g.depth) :
    record g.Q r=g.Q+6*ord r := by
  rw [record,PortRecordRoute.label,Nat.one_mul,Nat.add_sub_cancel_left]

theorem Padded.atRoute (h : Padded prior y trees) (r : Way prior) :
    Stored y (laneAt prior r) ((zone prior).heap.slot r) (head (zone prior).D 1 r)
      (speaker prior r) (pending prior r y) (pick prior r).direct (pick prior r).row := by
  unfold speaker pending laneAt pick pickAt
  by_cases live : ord r<(queue prior).length
  · rw [dite_eq_left live,ite_eq_left live]
    exact h.board.seeded.route r live
  rw [dite_eq_right live,ite_eq_right live]
  have len := cardinal prior
  have small := PortRecordRoute.small r
  change ord r<2^((zone prior).d+1) at small;rw [Nat.pow_succ] at small
  have rows := h.padding (ord r/2) (by omega) (by omega)
  have sl : (zone prior).heap.slot r=(zone prior).leaf+ord r := PortRecordRoute.slot _ r
  have desc : head (zone prior).D 1 r=(zone prior).desc+4*(ord r/2) :=
    PortRecordRoute.first _ r
  rw [recordEq,sl,desc]
  change Stored y _ _ _ (zone prior).p _ (decide (ord r%2=0)) true
  by_cases even : ord r%2=0
  · rw [decide_eq_true even,show 6*ord r=12*(ord r/2) by omega,
      show (zone prior).leaf+ord r=(zone prior).leaf+2*(ord r/2) by omega]
    exact rows.yes
  rw [decide_eq_false even,show (zone prior).Q+6*ord r=(zone prior).Q+12*(ord r/2)+6 by omega,
    show (zone prior).leaf+ord r=(zone prior).leaf+2*(ord r/2)+1 by omega]
  exact rows.no

theorem Padded.rangeAt (h : Padded prior y trees) (r : Way prior) :
    floor D.u.n (x.index 2)≤(zone prior).Q ∧
    (zone prior).Q≤laneAt prior r ∧ laneAt prior r+5<y.index 70 ∧
    y.index 70≤x.index 2+30*D.N := by
  have o := PortRecordRoute.small r
  change ord r<2^((zone prior).d+1) at o;rw [Nat.pow_succ] at o
  rw [laneAt,recordEq,h.total]
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,by omega,Filled.space D.positive⟩

#print axioms cardinal
#print axioms recordEq
#print axioms Padded.atRoute
#print axioms Padded.rangeAt

end PortSeedPair
