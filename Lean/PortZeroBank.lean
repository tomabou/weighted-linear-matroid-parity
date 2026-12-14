import PortZeroOrder
import BoardSample
import PortSeedRoots

/-! The verified physical four-bank image supplies exactly the two
positive-sender trees required by a live desk. No order transfer on
receiver decisions is used here. -/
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

omit [IntModule P] [LE P] [DecidableLE P] in
theorem orderPos (oriented : sample.s.desk.Oriented)
    (h : i∈sample.s.desk.shelf.axes) :
    sample.shot.task.g.pos i=sample.s.desk.s.g.pos i := by
  change decide (i∈sample.R)=_
  rcases List.mem_append.mp h with l|r
  · rw [oriented.1 _ l,decide_eq_true (sample.rows.symm.subset l)]
  have no : i∉sample.R := fun m=>Shelf.noCross sample.sparse (sample.rows.subset m) r
  rw [oriented.2 _ r,decide_eq_false no]

omit [IntModule P] [LE P] [DecidableLE P] in
theorem positive (oriented : sample.s.desk.Oriented)
    (m : i∈sample.s.desk.shelf.axes) :
    i∈labels sample.shot.task true row ↔ Eligible sample.s.desk row i := by
  unfold labels
  rw [List.mem_filter,PortRecordBank.chosen,orderPos oriented m]
  have present : i∈sample.shot.task.xs := sample.perm.symm.subset m
  have eq : sample.shot.task.g.role i=sample.s.desk.s.g.role i := rfl
  simp [present,Eligible,FiveScan.high,eq]
  grind

omit [IntModule P] in
theorem encoding (h : Banks x n R p sample.shot.task trees)
    (o : sample.s.desk.Oriented)
    (cell : ∀ i∈sample.s.desk.shelf.rows,∀ j∈sample.s.desk.shelf.cols,
      eval s i j=sample.s.desk.shelf.M i j) :
    Encoding s sample.s.desk x p :=
  ⟨o,fun _ m=>(h.words.small _ (sample.perm.symm.subset m)).1,
    fun _ m=>(h.words.read _ (sample.perm.symm.subset m)).1,
    fun _ m=>(h.words.read _ (sample.perm.symm.subset m)).2.1,
    fun _ m=>(h.words.read _ (sample.perm.symm.subset m)).2.2,cell⟩

variable {sc : Scalars P}
theorem fromBank (h : Banks x n R p sample.shot.task trees)
    (o : sample.s.desk.Oriented) (v : sample.s.desk.LiveState sc) (r : Bool) :
    Senders sample.s.desk r p (trees true r) := by
  intro q
  rw [(h.bank true r).perm.mem_iff,List.mem_map]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨i,(positive o (sample.perm.subset (PortRecordBank.ofLabels m))).mp m,e⟩
  rintro ⟨i,m,e⟩
  exact ⟨i,(positive o (v.live m.1)).mpr m,e⟩

#print axioms fromBank
#print axioms encoding
end PortZero
