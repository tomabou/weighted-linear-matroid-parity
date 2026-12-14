import PortOrderSweep
/-! Receiver order is literal shelf order, not just its permutation.
Only the sorted tail is packed numerically. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortController (nonbasis)
open SinglePortStart (roots units ordinaryLabels)
open PortLaunch (partition)

def tailList (D : Job F P) (row : Bool) :=
  if row then ((nonbasis D.u).erase (lead D.u D.d.line)).erase (trail D.u D.d.line)
  else PortPivot.residual D.u D.d

theorem headEq (D : Job F P) (row : Bool) :
    side D row=left D row::right D row::tailList D row := by
  cases row with
  | false => exact PortPivot.target_B D.even D.offer
  | true =>
    have ne : SinglePortStart.root D.u D.d.top ≠ trail D.u D.d.line := by
      have := (PortPivot.low_labels D.even D.offer.line).2
      unfold SinglePortStart.root;omega
    change SinglePortStart.root D.u D.d.mate ::
      (SinglePortStart.root D.u D.d.top :: (nonbasis D.u).erase (lead D.u D.d.line)).erase
      (trail D.u D.d.line) = _
    rw [List.erase_cons_tail (by simpa using ne)]
    rfl

theorem weakOrder (D : Job F P) (row : Bool) : (tailList D row).Pairwise (· < ·) := by
  cases row with
  | false =>
    apply List.Pairwise.erase
    apply List.Pairwise.erase
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (by
      intro j i h;change SinglePortStart.root _ _<SinglePortStart.root _ _
      unfold SinglePortStart.root;omega)
  | true =>
    change (((nonbasis D.u).erase _).erase _).Pairwise _
    apply List.Pairwise.erase
    apply List.Pairwise.erase
    rw [nonbasis,ordinaryLabels _ D.even,List.pairwise_append]
    refine ⟨List.pairwise_lt_range,?_,?_⟩
    · rw [ParityLayout.dc,units,List.map_map,List.pairwise_map]
      exact List.pairwise_lt_range.imp (by
        intro j i h
        change SinglePortStart.root D.u j+1<SinglePortStart.root D.u i+1
        unfold SinglePortStart.root;omega)
    intro i m j q
    have b := List.mem_range.mp m
    rw [ParityLayout.dc,units,List.map_map] at q
    obtain ⟨r,_,e⟩ := List.mem_map.mp q
    change SinglePortStart.root D.u r+1=j at e
    unfold SinglePortStart.root at e;omega

theorem exactRange (D : Job F P) (row : Bool) :
    (side D row).Nodup ∧ side D row ⊆ List.range (span D.u) := by
  have g := partition D
  have h := g.symm.nodup_iff.mpr List.nodup_range
  cases row
  · exact ⟨(List.pairwise_append.mp h).1,fun _ m=>g.symm.subset (List.mem_append_left _ m)⟩
  exact ⟨(List.pairwise_append.mp h).2.1,fun _ m=>g.symm.subset (List.mem_append_right _ m)⟩

theorem restEq (D : Job F P) (a : Desk F P) (row : Bool) (φ : Role) :
    (List.range (span D.u)).filter (fun i=>decide (need D a row φ i)) =
      (tailList D row).filter (fun i=>decide (a.s.g.role i=φ)) := by
  obtain ⟨nd,bound⟩ := exactRange D row
  rw [headEq] at nd
  obtain ⟨a₁,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨a₂,nd⟩ := List.nodup_cons.mp nd
  have eq (i : Nat) :
      i∈(List.range (span D.u)).filter (fun j=>decide (need D a row φ j)) ↔
        i∈(tailList D row).filter (fun j=>decide (a.s.g.role j=φ)) := by
    rw [List.mem_filter,List.mem_filter,decide_eq_true_eq,decide_eq_true_eq,need]
    constructor
    · rintro ⟨_,l,r,w,f⟩
      rw [headEq,List.mem_cons,List.mem_cons] at w
      exact ⟨(w.resolve_left l).resolve_left r,f⟩
    rintro ⟨m,f⟩
    have w : i∈side D row := by rw [headEq];exact .tail _ (.tail _ m)
    exact ⟨bound w,fun b=>a₁ (.tail _ (b ▸ m)),fun b=>a₂ (b ▸ m),w,f⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ l h=>False.elim (Nat.not_lt_of_ge (Nat.le_of_lt l) h))
    (List.pairwise_lt_range.filter _) ((weakOrder D row).filter _)
    (ParityAcyclic.full (nd.filter _) (fun i m=>(eq i).mpr m)
      (FiveScanCost.capacity (List.nodup_range.filter _) (fun i m=>(eq i).mp m)))

structure Order (D : Job F P) (a : Desk F P) : Prop where
  rows : a.shelf.rows=(phase2 D.u D.d).B
  cols : a.shelf.cols=(phase2 D.u D.d).N

theorem Order.all (o : Order D a) :
    (List.range (span D.u)).Perm a.shelf.axes := by
  change (List.range (span D.u)).Perm (a.shelf.rows++a.shelf.cols)
  rw [o.rows,o.cols];exact partition D

theorem Order.rail (o : Order D a) (row : Bool) (φ : Role) (p : Nat) :
    lanes a p row φ=one a p φ (left D row)++one a p φ (right D row)++
      rest D a p row φ (span D.u) := by
  have w : (if row then a.shelf.cols else a.shelf.rows)=side D row := by rw [o.rows,o.cols];rfl
  rw [lanes,audience,w,headEq,rest,restEq]
  by_cases l : a.s.g.role (left D row)=φ <;> by_cases r : a.s.g.role (right D row)=φ <;>
    simp [l,r,one]

theorem Order.size (o : Order D a) (row : Bool) (φ : Role) (p : Nat) :
    (lanes a p row φ).length≤D.N := by
  have eq : (if row then a.shelf.cols else a.shelf.rows)=side D row := by rw [o.rows,o.cols];rfl
  rw [lanes,audience,eq,List.length_map]
  obtain ⟨nd,sub⟩ := exactRange D row
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (FiveScanCost.capacity nd sub)
    (by rw [List.length_range];exact D.dim))

#print axioms Order.rail
end PortOrder
