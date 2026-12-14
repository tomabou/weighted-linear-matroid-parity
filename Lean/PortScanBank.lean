import PortScanLane
import PortIndexMaterialize

/-! Shape independence of the *physically* built index. Its tree
is built by bottom-up passes, not the reference median recursion.
Series equality uses the exact strip order, including tied keys. -/
namespace PortScanBank
open Lean.Grind PortScanTariff
open PortBill (physical)
open PortScanSort (levels padded)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open FiveScanIndex (Tree Good Index depth extract items)
open TensorBlocks (Table)
open PortChart (Runs Cmd)
open ParityPrice (Lex)
open ParityCode

variable {n W d k cutoff : Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open PortScanLane (build buildPaid cutPaid issuePaid)
open FiveScan (Task group stream)
open FiveScanFast (axis Stock Lane series start arranged trimmed seed contents Sorted)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {z : Task Nat Nat (Lex P) F} {x y : Ctrl F P} {r s : Bool}

omit [Field F] [DecidableEq F] [IntModule P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem size (z : Task Nat Nat (Lex P) F) (r s : Bool) :
    (axis z r s).length≤z.xs.length := by
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_mergeSort ..)))

variable {b : Stock z}

omit [Field F] [DecidableEq F] [IntModule P] [OrderedAdd P] in
theorem sorted (h : items b.t=axis z r s) : Sorted z b := by
  have p := arranged z r s
  rw [Sorted,contents] at p
  rw [Sorted,h]
  exact p

omit [Field F] [DecidableEq F] in
theorem exactSeries (sender : Nat) (h : items b.t=axis z r (!z.g.pos sender)) :
    series z (start z sender r b (sorted h))=stream z (sender,group z r) := by
  rw [←seed]
  by_cases a : z.g.role sender=.plus
  · simp only [start,a,↓reduceIte,series,FiveScanIndex.remaining,
      (trimmed z sender r b (sorted h)).2.1,
      (trimmed z sender r _ (arranged z r (!z.g.pos sender))).2.1,h,contents]
  simp only [start,a,↓reduceIte]

omit [OrderedAdd P] in
theorem materialize {alloc base : Nat} (z : Task Nat Nat (Lex P) F) (r s : Bool)
    (hn : 0<u.n) (hw : z.xs.length≤physical u.n)
    (lo : 100≤alloc) (input : 100≤x.index 80) (room : alloc+4*(axis z r s).length≤base)
    (sep : x.index 87≤base) (srcEnd : x.index 87=x.index 80+(axis z r s).length)
    (dst : x.index 81=base) (bank : x.index 96=base) (queue : x.index 99=(axis z r s).length)
    (ready : x.index 60=alloc) (zero : x.index 65=0) (zz : x.index 84=0)
    (read : ∀ i (h : i<(axis z r s).length), x.index (x.index 80+i)=(axis z r s)[i])
    (present : ∀ i∈axis z r s, 100≤i ∧ i<alloc ∧ x.index i=z.g.block i+1)
    (tab : Table) (sc : Scalars P) :
    ∃ y, ∃ b : Stock z, Runs sc u PortIndexMaterialize.program x y (3*physical u.n*packet tab u.n) ∧
      y.index 60=alloc+4*(axis z r s).length ∧
      Resident (alloc+4*(axis z r s).length) z.g.block y.index b.t (y.index base) ∧
      items b.t=axis z r s ∧ Sorted z b := by
  obtain ⟨y,t,w,e,resident,ok,list,dep⟩ := PortIndexMaterialize.run (sc:=sc) (u:=u)
    z.g.block (axis z r s) lo input room sep srcEnd dst bank queue ready zero zz read present
  have len := size z r s
  let b : Stock z := ⟨t,ok,Nat.le_trans dep (Nat.succ_le_succ (FiveIndexCost.monotone len))⟩
  exact ⟨y,b,w.mono (buildPaid tab hn (Nat.le_trans len hw)),e,resident,list,sorted (b:=b) list⟩

#print axioms size
#print axioms sorted
#print axioms exactSeries
#print axioms materialize
end PortScanBank
