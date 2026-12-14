import PortOwnerAwake
import PortCutoffSeek
import PortOwnerView
namespace PortChart.Cutoff
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortStrips (Parked Preserved Shadow)
open PortChart.Exit.Sweeper (Realized)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.RoundState.Rotor (Sheet)
open ParityPrice (Lex)
variable {num past : Nat→Nat} {ms : Nat→Option Nat} {cap : Option (Lex P)}
  {X : Sheet F P} {i n : Nat}
open PortRefresh (task)
open PortOwnerView (AwakeView)
open PortLaneProofBill (orient)
variable {b : Desk F P} {ds : Nat→Option Nat}

/-- A change of owner numbers does not affect the stable order, including all
ties and unsuccessful probes. The block comparison only occurs on the grid. -/
theorem orderedAwake (c : FiveScan.Task Nat Nat (Lex P) F) :
    FiveScan.order c=PortLaneOrder.mergeRows (FiveScan.earlier c)
      ((FiveScan.lanes c).map (FiveScan.stream c)) := by
  refine PortLaneOrder.built _ _ _ ?_ ?_ (FiveScan.cursor c) _ _
    (by rw [FiveScan.lanes,FiveScan.two];exact Nat.le_of_lt Nat.lt_log2_self)
  · intro i j k
    simp only [FiveScan.earlier,decide_eq_true_eq]
    grind
  intro i j
  simp only [FiveScan.earlier,decide_eq_true_eq]
  grind

theorem renamedAwake (view : AwakeView a b ms ds) (p : Plan t u R x r b) (amount : Option (Lex P)) :
    FiveScan.order (task u.n b amount)=FiveScan.order (task u.n a amount) := by
  let c := task u.n b amount
  let e := task u.n a amount
  have xs : c.xs=e.xs := by simp only [c,e,Desk.ordered,PortRefresh.rows,PortRefresh.cols,view.shelf]
  have pos : c.g.pos=e.g.pos := by simp only [c,e,Desk.ordered,PortRefresh.rows,view.shelf]
  have roles : c.g.role=e.g.role := view.roles
  have heights : c.g.h=e.g.h := view.height
  have due : FiveScan.due c=FiveScan.due e := by
    funext i
    simp only [FiveScan.due,ParityGuard.deadline,heights,roles]
  have cmp : FiveScan.earlier c=FiveScan.earlier e := by
    funext i j
    simp only [FiveScan.earlier,due]
  have ht : FiveScan.heightLe c=FiveScan.heightLe e := by
    funext i j
    simp only [FiveScan.heightLe,heights]
  have hi : FiveScan.high c=FiveScan.high e := by
    funext i
    simp only [FiveScan.high,roles]
  have lanes : FiveScan.lanes c=FiveScan.lanes e := by
    simp only [FiveScan.lanes,FiveScan.group,FiveScan.sortedAxis,xs,ht,hi]
  have mem (i) (m:i∈e.xs) : i∈a.shelf.axes := by
    rw [←view.shelf]
    exact p.same.subset (show i∈c.xs by rwa [xs])
  change FiveScan.order c=FiveScan.order e
  rw [orderedAwake,orderedAwake,cmp,lanes]
  apply congrArg (PortLaneOrder.mergeRows _)
  apply List.map_congr_left
  intro lane m
  obtain ⟨i,si,m⟩:=List.mem_flatMap.mp m
  have step (k : Bool) :
      FiveScan.stream c (i,FiveScan.group e k)=FiveScan.stream e (i,FiveScan.group e k) := by
    apply List.filter_congr
    intro pair hp
    obtain ⟨j,mj,rfl⟩:=List.mem_map.mp hp
    have sj := (List.mergeSort_perm _ _).subset (List.mem_filter.mp mj).1
    have cell : c.g.block i=c.g.block j ↔ e.g.block i=e.g.block j :=
      view.same (mem i si) (mem j sj)
    have low (v) : FiveScan.below c v=FiveScan.below e v := rfl
    simp only [FiveScan.eligible,roles,pos,heights,due,low]
    simp only [ne_eq,cell]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact step true
  · exact step false

theorem observedAwake (view : AwakeView a b ms ds) (n : Nat) (amount : Option (Lex P)) (e : Nat×Nat) :
    orient (task n b amount) e=orient (task n a amount) e ∧
    FiveScan.lookup (task n b amount) e=FiveScan.lookup (task n a amount) e ∧
    FiveScan.due (task n b amount) e=FiveScan.due (task n a amount) e := by
  simp only [orient,FiveScan.lookup,FiveScan.due,ParityGuard.deadline,task,Desk.ordered,
    PortRefresh.rows,PortRefresh.cols,view.shelf,view.roles,view.height]
  exact ⟨rfl,rfl,rfl⟩

theorem runEqAwake (view : AwakeView a b ms ds) (p : Plan t u R x r b) (amount : Option (Lex P)) :
    FiveScan.run (task u.n b amount)=FiveScan.run (task u.n a amount) := by
  rw [(FiveScan.verified _).1,(FiveScan.verified _).1,renamedAwake view p]
  generalize FiveScan.order (task u.n a amount)=xs
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [FiveScan.inspect,FiveScan.inspect,(observedAwake view u.n amount e).2.1,
      (observedAwake view u.n amount e).2.2,ih]


#print axioms orderedAwake
#print axioms renamedAwake
#print axioms observedAwake
#print axioms runEqAwake

end PortChart.Cutoff
