import PortZeroInitial

/-! Erasures and the two moved root coordinates do not alter the order
of any possible hit. This is stronger than a set-level permutation of
the receiver array. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

open PortLaunch (Sorted desk actual roleRead readExact partition)
open PortPivot (phase2 root_lt resumeH atRoot rootCost clock phase2_passive low_labels)
open PortController (nonbasis)
open SinglePortStart (ordinaryLabels units)
open ParityLayout (dc)
open ParityGuard (Role)
variable {D : Job F P}

theorem firstErase (f : Nat→Outcome) (xs : List Nat) (hi : f i=none) :
    first f (xs.erase i)=first f xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases e : j=i
    · subst j
      rw [List.erase_cons_head,first,hi]
    rw [List.erase_cons_tail (by simpa using e),first,first,ih]

theorem firstSilent (f : Nat→Outcome) (xs : List Nat) (no : ∀ i∈xs,f i=none) :
    first f xs=none := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [first,no i List.mem_cons_self]
    exact ih (fun j m=>no j (List.mem_cons_of_mem i m))

theorem silentRows (h : Sorted tab D z) (r : i∈(axisDesk tab D z).shelf.rows) :
    expected (axisDesk tab D z) p i=none := by
  apply Decidable.byContradiction
  intro e
  obtain ⟨_,_,_,hit⟩ := unpack h e
  exact Shelf.noCross h.valid.sparse r (h.valid.sparse.2 _ _ hit).2

theorem onlyIdle (h : Sorted tab D z) (e : expected (axisDesk tab D z) p j≠none) :
    (axisDesk tab D z).s.g.role j=.idle := by
  have off : (axisDesk tab D z).s.g.role j≠.plus := by
    intro plus
    change (PortLaunch.load D.u D.sc z).g.role j=.plus at plus
    rw [roleRead h.fresh.signed] at plus
    obtain ⟨i,m,_,rfl|rfl⟩ := actual D plus
    · exact e (fell h m)
    exact e (dark h _)
  change (if _ then Role.plus else Role.idle) = .idle
  split
  · rename_i condition
    apply False.elim;apply off
    unfold axisDesk desk PortLaunch.load PortLaunch.launchFrame
    simp only [condition,↓reduceIte]
  rfl

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem allAxes (_h : Sorted tab D z) (xs : List Nat) :
    first (offer (axisDesk tab D z) p) (xs.map (ptr p)) =
      first (expected (axisDesk tab D z) p) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,first,first,offer,PortScanLift.name,ih]

theorem filterAxes (h : Sorted tab D z) (xs : List Nat) :
    first (expected (axisDesk tab D z) p)
      (xs.filter (fun j=>decide ((axisDesk tab D z).s.g.role j=.idle))) =
    first (expected (axisDesk tab D z) p) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons,first]
    split
    · rw [first,ih]
    next n =>
      have no : expected (axisDesk tab D z) p i=none := by
        apply Decidable.byContradiction
        exact fun ne=>n (decide_eq_true (onlyIdle h ne))
      rw [no];exact ih

theorem firstColumns (h : Sorted tab D z) :
    first (expected (axisDesk tab D z) p) (axisDesk tab D z).shelf.cols =
    first (expected (axisDesk tab D z) p) (List.range (D.u.n+D.u.m)) := by
  let a := axisDesk tab D z
  have cols : (axisDesk tab D z).shelf.cols = SinglePortStart.root D.u D.d.mate ::
      (SinglePortStart.root D.u D.d.top :: (nonbasis D.u).erase (PortPivot.lead D.u D.d.line)).erase
      (PortPivot.trail D.u D.d.line) := by rw [startupCols h];rfl
  have row : a.shelf.rows=PortPivot.trail D.u D.d.line :: PortPivot.lead D.u D.d.line ::
      PortPivot.residual D.u D.d := by unfold a;rw [startupRows h,PortPivot.target_B D.even D.offer]
  have trail : PortPivot.trail D.u D.d.line∈a.shelf.rows := by rw [row];simp
  have lead : PortPivot.lead D.u D.d.line∈a.shelf.rows := by rw [row];simp
  have tail : first (expected a p) (dc (units D.u)) =none := by
    apply firstSilent
    intro i m
    obtain ⟨⟨k,j⟩,mk,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,_,same⟩ := List.mem_map.mp mk
    have e := congrArg Prod.snd same
    change SinglePortStart.root D.u r+1=j at e
    subst j;exact dark h r
  rw [cols,first,fell h D.offer.col]
  change first _ (List.erase _ _)=_
  rw [firstErase _ _ (silentRows h trail),first,fell h D.offer.row]
  change first _ (List.erase _ _)=_
  rw [firstErase _ _ (silentRows h lead),nonbasis,ordinaryLabels _ D.even,firstAppend,tail]
  cases first (expected (axisDesk tab D z) p) (List.range (D.u.n+D.u.m)) <;> rfl

theorem initialOrder (h : Sorted tab D z) (p : Nat) :
    first (expected (axisDesk tab D z) p) (List.range (D.u.n+D.u.m)) =
      (post (axisDesk tab D z)).map (PortScanLift.edge p) := by
  have m : (axisDesk tab D z).meet=none := h.noMeet
  rw [post,m]
  change _=((axisDesk tab D z).probe .idle).map _
  rw [←byRole,←firstAppend,lanes,lanes,←List.map_append,audienceEq,allAxes h,
    Desk.domain,filterAxes h,Shelf.axes,firstAppend,
    firstSilent _ _ (fun _ mem=>silentRows h mem),firstColumns h]
  rfl

#print axioms initialOrder
end PortZero
