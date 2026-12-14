import PortAtlasBase

/-! The seed plan follows from the physical four-bank postcondition.
No summary of the sender mask or heap geometry is a caller parameter. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine
open PortChart hiding physical
open PortRecordBank (labels Trees)
open PortLaunch.Records (base)
open PortSeedPair (Plan)
open PortScanArena (order)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

def labelsOf (prior : Request t price D x) (row : Bool) :=
  labels prior.task true row

theorem span (prior : Request t price D x) :
    prior.task.xs.length≤4*D.u.n := by
  have p := (PortLaunch.partition D).length_eq
  have a := (PortLaunch.canonicalAxes D).2.1.length_eq
  have b := (PortLaunch.canonicalAxes D).2.2.length_eq
  change (PortLaunch.orderedR D++PortLaunch.orderedC D).length≤_
  rw [List.length_range,List.length_append] at p
  rw [List.length_append]
  unfold PortController.span at p
  have := D.m
  omega

theorem classBound (prior : Request t price D x) (row) :
    (labelsOf prior row).Pairwise (· < ·) ∧
    ∀ i∈labelsOf prior row,i<8*D.u.n := by
  unfold labelsOf
  have eq := PortClass.exactLabels (z:=prior.task) (g:=PortClass.encode prior.task) (R:=PortLaunch.orderedR D)
    (C:=PortLaunch.orderedC D) rfl (fun _=>rfl) (PortLaunch.canonicalAxes D).1.1
    (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _)
    (PortRole.labelBound D) (PortRole.shown D) (fun _ _=>rfl) true row
  rw [←eq]
  exact ⟨PortClass.ordered _ _ _ _ _,fun i h =>
    Nat.lt_of_lt_of_le (PortClass.member.mp h).1 (by omega)⟩

theorem ready (h : Ready prior y trees) :
    Plan y D.u.n (x.index 2) (base t D) (labelsOf prior true) (labelsOf prior false) := by
  have high := h.heap.high
  have first := h.heap.send.low
  have last := h.heap.send.high
  have mid := h.heap.send.mid
  have link := h.heap.send.link
  have stop := h.heap.send.stop
  have r := h.arena.above
  have bound := order t D.u
  have dim : y.index 1=D.N := h.chart.buffer.live.factors.dim
  have baseLow := PortLaunch.Records.apart t D
  have p := h.heap.pointer
  have pos := D.positive
  have posN : 64≤D.N := by unfold Job.N;omega
  have eq : physical D.u.n=D.N := rfl
  have lo : 100≤y.index 23 := by rw [p];unfold base;unfold Job.N at *;omega
  have room : y.index 23+64*D.u.n≤y.index 97 := by
    change y.index 23+D.N≤_
    rw [p,high]
    unfold base;omega
  obtain ⟨fr,sr⟩ := classBound prior true
  obtain ⟨fc,scol⟩ := classBound prior false
  refine ⟨⟨pos,dim,lo,room,by decide,by decide,first,by omega,mid,h.heap.send.rows,fr,sr⟩,
    ⟨pos,dim,lo,room,by decide,by decide,by omega,by omega,stop,h.heap.send.cols,fc,scol⟩,
    high,p,by omega,?_⟩
  have k := h.heap.send.count
  have sz : (PortRecordStart.senders prior.task).length ≤ 4*D.u.n :=
    Nat.le_trans (List.length_filter_le _ _) (span prior)
  unfold labelsOf
  omega

#print axioms span
#print axioms classBound
#print axioms ready

end PortAtlas

