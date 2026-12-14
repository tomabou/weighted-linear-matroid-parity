import PortClockRenew
import PortZeroProgram

/-! After the first positive price adjustment, the two moved roots are
no longer dismissible by the original strict root-price comparison.
They precede all ordinary columns in the actual desk, in the order
mate then top. All passive columns and all row targets are silent. -/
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

open PortLaunch.Records (base)
open PortCold (Prepared)
variable {price : Cmd} {prior : PortRosterBootPC.Ready tab price D z}

open PortClockShift (Renew)
open ParityPrice (Lex)
variable {δ : Lex P}

abbrev pulse (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P) :=
  (prior.toSorted.sample.s.tick δ).desk

abbrev highA (D : Job F P) := SinglePortStart.root D.u D.d.mate
abbrev highB (D : Job F P) := SinglePortStart.root D.u D.d.top

theorem sourceHit (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P)
    (mi : (pulse prior δ).s.g.role i=.plus)
    (nz : (pulse prior δ).shelf.M i j≠0 ∨ (pulse prior δ).shelf.M j i≠0) :
    (axisDesk tab D z).shelf.M i j≠0 := by
  have v := prior.toSorted
  have sp : (axisDesk tab D z).shelf.Sparse := v.valid.sparse
  change (PortLaunch.load D.u D.sc z).g.role i=.plus at mi
  rw [roleRead v.fresh.signed] at mi
  change (axisDesk tab D z).shelf.M i j≠0 ∨ (axisDesk tab D z).shelf.M j i≠0 at nz
  obtain ⟨r,lt,keep,rfl|rfl⟩ := actual D mi
  · have row : SinglePortStart.root D.u r∈(axisDesk tab D z).shelf.rows := by
      rw [startupRows v,PortPivot.target_B D.even D.offer]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ keep)
    exact nz.resolve_right (fun t=>Shelf.noCross sp row (sp.2 _ _ t).2)
  rcases nz with c|c
  · exact c
  rw [startupCell v] at c
  exact False.elim (c (phase2_passive D.even _ _))

theorem noMutual (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P)
    (mi : (pulse prior δ).s.g.role i=.plus) (mj : (pulse prior δ).s.g.role j=.plus)
    (nz : (pulse prior δ).shelf.M i j≠0 ∨ (pulse prior δ).shelf.M j i≠0) : False := by
  have m := sourceHit prior δ mi nz
  have v := prior.toSorted
  change (PortLaunch.load D.u D.sc z).g.role j=.plus at mj
  rw [roleRead v.fresh.signed] at mj
  obtain ⟨r,_,keep,rfl|rfl⟩ := actual D mj
  · have row : SinglePortStart.root D.u r∈(axisDesk tab D z).shelf.rows := by
      rw [startupRows v,PortPivot.target_B D.even D.offer]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ keep)
    exact Shelf.noCross v.valid.sparse row (v.valid.sparse.2 _ _ m).2
  rw [startupCell v] at m
  exact m (phase2_passive D.even _ _)

theorem noPP (h : Renew prior δ x trees) : (pulse prior δ).meet=none :=
  h.live.exactMeet.mpr fun _ _ a b _ _ e=>noMutual prior δ a b e

theorem opened (h : Renew prior δ x trees) : (pulse prior δ).discover≠none :=
  fun no=>h.openChart (h.live.closed (noPP h) no)

theorem hitAfter (e : expected (pulse prior δ) p j≠none) :
    ∃ i, (pulse prior δ).shelf.M i j≠0 ∧ (pulse prior δ).s.g.role j=.idle := by
  let a := pulse prior δ
  change expected a p j≠none at e
  cases y : a.sender j with
  | none => simp [expected,y] at e
  | some i =>
    have test : a.test (i,j)=true := by
      by_cases x : a.test (i,j)=true
      · exact x
      simp [expected,y,x] at e
    have sp : a.shelf.Sparse := prior.toSorted.valid.sparse
    have hit := (Desk.contact sp).mp test
    have plus := (sent y).1
    refine ⟨i,sourceHit prior δ plus hit,?_⟩
    have off : (pulse prior δ).s.g.role j≠.plus := fun h=>noMutual prior δ plus h hit
    change (if _ then Role.plus else Role.idle)=.idle
    split
    · rename_i condition
      apply False.elim;apply off
      change (if _ then Role.plus else Role.idle)=.plus
      simp only [condition,↓reduceIte]
    rfl

theorem darkAfter (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P) (i : Nat) :
    expected (pulse prior δ) p (SinglePortStart.root D.u i+1)=none := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨j,m,_⟩ := hitAfter ne
  change (axisDesk tab D z).shelf.M _ _≠0 at m
  rw [startupCell prior.toSorted] at m
  exact m (phase2_passive D.even i j)

theorem rowAfter (m : i∈(pulse prior δ).shelf.rows) :
    expected (pulse prior δ) p i=none := by
  apply Decidable.byContradiction
  intro e
  obtain ⟨_,hit,_⟩ := hitAfter e
  have sp : (pulse prior δ).shelf.Sparse := prior.toSorted.valid.sparse
  exact Shelf.noCross sp m (sp.2 _ _ hit).2

#print axioms opened
#print axioms hitAfter
end PortZero
