import PortRecordFour
import PortScanBank

/-! Exact complete four-bank source for a lifted task. Neither the
stock trees nor their tie order are supplied by a task oracle. -/
namespace PortRecordBank
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key
open PortRecordScale (Source ptr)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanTariff (packet)
open FiveScanIndex (Tree items)
open FiveScan (Task)
open ParityPrice (Lex)
open PortDeadlineMerge (key)
open FiveScanFast (Stock axis)

variable {F P : Type} {n R p l k : Nat} {x y : Ctrl F P} {r s : Bool} {t : Tree Nat Nat}
  {z : Task Nat Nat (Lex P) F}

theorem ofLabels {i : Nat} (m : i∈labels z r s) : i∈z.xs :=
  (List.mem_filter.mp m).1

def tag (p : Nat) (z : Task Nat Nat (Lex P) F) := (PortScanLift.task p z).g.block

theorem tagged (p : Nat) (z : Task Nat Nat (Lex P) F) (i : Nat) :
    tag p z (point p i)=z.g.block i := by
  change z.g.block (PortScanLift.raw p (PortLaunch.Records.ptr p i))=_
  rw [PortScanLift.name]

theorem prepare (a : Source x n l k (labels z r s)) (lo : l<58) (hi : k<58)
    (blocks : ∀ i∈z.xs, x.index (point (x.index 23) i)=z.g.block i+1) :
    Ready x n l k (labels z r s) (tag (x.index 23) z) := by
  refine ⟨a,lo,hi,fun i m => ?_⟩
  change x.index (point (x.index 23) i)=tag (x.index 23) z (point (x.index 23) i)+1
  rw [tagged,blocks i (ofLabels m)]

variable [LE P] [DecidableLE P]
structure Actual (y : Ctrl F P) (n R p : Nat) (z : Task Nat Nat (Lex P) F)
    (r s : Bool) (t : Tree Nat Nat) : Prop
    extends Stable y n R p (labels z r s) (tag p z) t where
  exactOrder : items t = axis (PortScanLift.task p z) r s

def Actual.stock (h : Actual y n R p z r s t) : Stock (PortScanLift.task p z) :=
  ⟨t,h.good,Nat.le_trans h.height (Nat.succ_le_succ (FiveIndexCost.monotone (by
    rw [PortScanLift.size]
    exact List.length_filter_le _ _)))⟩

variable [Std.IsLinearOrder P]
theorem Actual.sorted (h : Actual y n R p z r s t) :
    FiveScanFast.Sorted (PortScanLift.task p z) h.stock :=
  PortScanBank.sorted h.exactOrder

theorem actual (h : Stable y n (start (x.index 97) n r s) (x.index 23)
    (labels z r s) (tag (x.index 23) z) t)
    (a : Source x n l k (labels z r s)) (e : Fixed (x.index 97) x y)
    (auth : ∀ i∈z.xs, key x (point (x.index 23) i)=z.g.h i) :
    Actual y n (start (x.index 97) n r s) (x.index 23) z r s t := by
  refine ⟨h,h.axisEq a.ordered ?_⟩
  intro i m
  have b := a.small i m
  have c := a.arena
  rw [←auth i (ofLabels m)]
  unfold key
  rw [e.vals _ (by unfold point;omega),e.vals _ (by unfold point;omega)]

variable [IntModule P] [OrderedAdd P]
theorem Actual.series (sender : Nat)
    (h : Actual y n R p z r (!(PortScanLift.task p z).g.pos sender) t) :
    FiveScanFast.series (PortScanLift.task p z)
      (FiveScanFast.start (PortScanLift.task p z) sender r h.stock h.sorted) =
    FiveScan.stream (PortScanLift.task p z)
      (sender,FiveScan.group (PortScanLift.task p z) r) :=
  PortScanBank.exactSeries (b:=h.stock) sender h.exactOrder

variable [Field F] [DecidableEq F] {sc : Scalars P} {u : Input F P}

omit [OrderedAdd P] in
theorem batchFor (T : Table) (z : Task Nat Nat (Lex P) F)
    (a : Source x n 27 28 (labels z true true)) (b : Source x n 29 30 (labels z true false))
    (c : Source x n 31 32 (labels z false true)) (d : Source x n 33 34 (labels z false false))
    (blocks : ∀ i∈z.xs, x.index (point (x.index 23) i)=z.g.block i+1)
    (auth : ∀ i∈z.xs, key x (point (x.index 23) i)=z.g.h i) :
    ∃ y, ∃ t : Trees, Runs sc u batch x y (12*physical n*packet T n) ∧
      Frame (x.index 97) (x.index 97+24*physical n) x y ∧
      y.index 97=x.index 97+24*physical n ∧
      ∀ r s, Actual y n (start (x.index 97) n r s) (x.index 23) z r s (t r s) := by
  obtain ⟨y,t,h,e,f,v⟩ := batchRun (sc:=sc) (u:=u) (L:=labels z) T
    (prepare a (by decide) (by decide) blocks) (prepare b (by decide) (by decide) blocks)
    (prepare c (by decide) (by decide) blocks) (prepare d (by decide) (by decide) blocks)
  refine ⟨y,t,h,e,f,fun r s => ?_⟩
  cases r <;> cases s
  · exact actual (v _ _) d e.toFixed auth
  · exact actual (v _ _) c e.toFixed auth
  · exact actual (v _ _) b e.toFixed auth
  · exact actual (v _ _) a e.toFixed auth

#print axioms ofLabels
#print axioms tagged
#print axioms prepare
#print axioms Actual.sorted
#print axioms actual
#print axioms Actual.series
#print axioms batchFor

end PortRecordBank
