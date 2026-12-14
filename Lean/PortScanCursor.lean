import PortScanTariff
import PortIndexExtract

/-! Charge the full executable persistent-cursor pop, not a
pointer-machine surrogate. Counts include parent-frame writes,
homogeneous subtree pruning, and the persistent rebuild on unwind. -/
namespace PortScanCursor
open Lean.Grind PortBill PortScanTariff
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open FiveScanIndex (Tree extract depth)
open TensorBlocks (Table)
open PortChart (Runs)
open ParityCode

variable {n W d k cutoff : Nat}

theorem high (hn : 0<n) (hw : W≤physical n) :
    FiveIndexCost.depth W≤PortDeadlineBudget.height (physical n)+1 := by
  have b : 2≤physical n := by unfold physical;omega
  have m := FiveIndexCost.monotone (Nat.mul_le_mul b hw)
  unfold FiveIndexCost.depth PortDeadlineBudget.height
  omega

theorem pop (t : Table) (hn : 0<n) (hw : W≤physical n) (hd : d≤FiveIndexCost.depth W) :
    80*d+2≤3*packet t n := by
  have := high hn hw
  unfold packet
  omega

theorem packetized (t : Table) (hn : 0<n) (hw : W≤physical n) (hd : d≤FiveIndexCost.depth W)
    {q : Nat} (hq : q≤PortDeadlineBudget.height W) :
    (80*d+2) + readFee t n + (28*q+4) + 64 ≤ 4*packet t n := by
  have a := pop t hn hw hd
  have b := packetFits t hw hq
  omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {x : Ctrl F P} {t : Tree Nat Nat} {blockOf : Nat→Nat}

theorem run (tab : Table) (sc : Scalars P) (u : Input F P) (hn : 0<u.n)
    (hw : W≤physical u.n) (hd : depth t≤FiveIndexCost.depth W)
    (en : Entered cutoff k blockOf t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) :
    ∃ y, Runs sc u PortIndexExtract.program x y (3*packet tab u.n) ∧
      y.index 83=(extract blockOf k t).1.getD 0 ∧
      (∃ shift≤4*depth t, y.index 60=cutoff+shift ∧
        Resident (cutoff+shift) blockOf y.index (extract blockOf k t).2 (y.index 86)) ∧
      y.index 93=x.index 87 ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,r,out⟩ := PortIndexExtract.run (sc:=sc) (u:=u) en allocator top room
  exact ⟨y,r.mono (pop _ hn hw hd),out⟩

#print axioms pop
#print axioms packetized
#print axioms run
end PortScanCursor
