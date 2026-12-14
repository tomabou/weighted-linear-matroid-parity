import PortZeroPass
import PortColdStage

/-! Specialization to the first physical desk. The only immediate hits
are ordinary (low-index) nonbasic columns. In particular, moved roots
cannot change the receiver tie order: their root prices are strictly
ordered, while all launch mates have zero columns. -/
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
abbrev axisDesk (tab : Table) (D : Job F P) (x : Ctrl F P) := desk D.u D.sc tab x

theorem full (h : Sorted tab D z) :
    (List.range (PortController.span D.u)).Perm (axisDesk tab D z).shelf.axes := by
  unfold axisDesk;rw [h.panel]
  simpa only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil] using partition D

theorem startupCell (h : Sorted tab D z) :
    (axisDesk tab D z).shelf.M=(phase2 D.u D.d).M := by
  unfold axisDesk;rw [h.panel]

theorem startupRows (h : Sorted tab D z) :
    (axisDesk tab D z).shelf.rows=(phase2 D.u D.d).B := by
  unfold axisDesk;rw [h.panel];simp [Shelf.rows]

theorem startupCols (h : Sorted tab D z) :
    (axisDesk tab D z).shelf.cols=(phase2 D.u D.d).N := by
  unfold axisDesk;rw [h.panel];simp [Shelf.cols]

theorem startPrice (h : Sorted tab D z) (m : i∈(axisDesk tab D z).shelf.axes) :
    (axisDesk tab D z).s.g.h i=resumeH D.u D.sc D.x D.d i :=
  readExact h.fresh.signed (List.mem_range.mp ((full h).mem_iff.mpr m))

theorem unpack (h : Sorted tab D z) (e : expected (axisDesk tab D z) p j≠none) :
    ∃ i, i<D.u.m ∧
      (axisDesk tab D z).s.g.h (SinglePortStart.root D.u i)= -(axisDesk tab D z).s.g.h j ∧
      (axisDesk tab D z).shelf.M (SinglePortStart.root D.u i) j≠0 := by
  let a := axisDesk tab D z
  change expected a p j≠none at e
  cases y : a.sender j with
  | none => simp [expected,y] at e
  | some i =>
    have test : a.test (i,j)=true := by
      by_cases x : a.test (i,j)=true
      · exact x
      simp [expected,y,x] at e
    obtain ⟨plus,eq⟩ := sent y
    change (PortLaunch.load D.u D.sc z).g.role i=.plus at plus
    rw [roleRead h.fresh.signed] at plus
    have hit := (Desk.contact h.valid.sparse).mp test
    obtain ⟨k,l,keep,rfl|rfl⟩ := actual D plus
    · have row : SinglePortStart.root D.u k∈a.shelf.rows := by
        unfold a;rw [startupRows h,PortPivot.target_B D.even D.offer]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ keep)
      exact ⟨k,l,eq,hit.resolve_right (fun t=>Shelf.noCross h.valid.sparse row
        (h.valid.sparse.2 _ _ t).2)⟩
    rcases hit with l'|r'
    · have row := (h.valid.sparse.2 _ _ l').1
      change SinglePortStart.root D.u k+1∈(axisDesk tab D z).shelf.rows at row
      rw [startupRows h] at row
      exact False.elim ((PortPivot.launch_member D.even D.offer l).2 row)
    apply False.elim
    apply r'
    change (axisDesk tab D z).shelf.M j _=_
    rw [startupCell h]
    exact phase2_passive D.even k j

theorem dark (h : Sorted tab D z) (i : Nat) :
    expected (axisDesk tab D z) p (SinglePortStart.root D.u i+1)=none := by
  apply Decidable.byContradiction
  intro e
  obtain ⟨k,_,_,c⟩ := unpack h e
  rw [startupCell h] at c
  exact c (phase2_passive D.even i _)

theorem fell (h : Sorted tab D z) (hi : i<D.u.m) :
    expected (axisDesk tab D z) p (SinglePortStart.root D.u i)=none := by
  apply Decidable.byContradiction
  intro e
  obtain ⟨k,hk,eq,c⟩ := unpack h e
  have sp : (axisDesk tab D z).shelf.Sparse := h.valid.sparse
  obtain ⟨l,r⟩ := sp.2 _ _ c
  have ne : k≠i := by rintro rfl;exact Shelf.noCross sp l r
  have missing : SinglePortStart.root D.u i∉(axisDesk tab D z).shelf.rows :=
    fun t=>Shelf.noCross sp t r
  rw [startPrice h (List.mem_append_left _ l), startPrice h (List.mem_append_right _ r)] at eq
  rw [startupRows h] at l missing
  simp only [resumeH,l,missing,↓reduceIte,atRoot D.even] at eq
  rcases Nat.lt_or_gt_of_ne ne with a|b
  · have lt := root_lt D.stamped hi a (clock D.sc D.u D.x D.d);grind
  have lt := root_lt D.stamped hk b (clock D.sc D.u D.x D.d);grind

#print axioms unpack
#print axioms fell
end PortZero
