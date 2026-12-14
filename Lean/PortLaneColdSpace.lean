import PortLaneSceneStart
import PortColdStage

/-! All matrix and owner-directory ranges outside the scan arena,
derived from the actual post-reservation, post-padding controller. -/
namespace PortLaneColdSpace
open Lean.Grind PortChart ParityCode
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open FiveBound (width)
open PortLaneMatrixFrame (Space)
open PortScanArena (limit order below)

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y : Ctrl F P} {price : Cmd} {t : Table} {D : Job F P}
  {prior : PortRosterBootPC.Ready t price D x} {trees : PortRecordBank.Trees}

theorem space (h : PortCold.Prepared prior y trees) (wide : 128≤header t) :
    let R := x.index 2
    let H := limit D.u.n R
    Space t D.N (width D.u.n) (directory t D.u.n) R H (PortLaneRAMRead.tape y) ∧
    128≤y.index (header t+6) ∧ D.N≤64*width D.u.n*width D.u.n ∧
    (∀ i, i=3 ∨ (header t≤i ∧ i≤header t+6) →
      (i<queueBase t D.u ∨ positions t D.u≤i) ∧ i<R) := by
  let buf := h.chart.first.resident.buffer
  have dim : D.N=64*D.u.n := rfl
  have ahead := h.arena.above
  have npos : 0<D.N := by have := D.positive;omega
  have between := below t D.u
  have layout := order t D.u
  have over : PortFreshBank.top t D.u≤x.index 2 := by omega
  have directoryLow : header t+8≤directory t D.u.n := between.1
  have dirKey : directory t D.u.n≤PortScanArena.key t D.u.n := between.2.1
  have keyBank : PortScanArena.key t D.u.n≤PortFreshBank.top t D.u := between.2.2.2
  have keyOld : PortScanArena.key t D.u.n≤x.index 2 := Nat.le_trans keyBank over
  have dirOld : directory t D.u.n≤x.index 2 := Nat.le_trans dirKey keyOld
  have guard : 128≤x.index 2 := by omega
  have Hlarge : x.index 2≤limit D.u.n (x.index 2) := Nat.le_add_right _ _
  have cache : limit D.u.n (x.index 2)≤y.index (header t+6) := by
    have btop := h.arena.safe
    have b := (buf.live.base 0 npos 0 npos).2.1
    change y.index (header t+1)+0*D.N+0<y.index (header t+6) at b
    have b' : y.index (header t+1)<y.index (header t+6) := by simpa using b
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt btop b')
  have v : limit D.u.n (x.index 2)≤y.index 3 := by
    have b := h.arena.safe
    have q := buf.live.order.base
    have l := buf.live.order.left
    have r := buf.live.order.right
    have k := buf.live.order.factors
    simp only [PortChart.tape] at q l r k
    omega
  have aDir : y.index (header t+5)+D.N=directory t D.u.n := buf.ptr.symm
  have ownersR : y.index (header t+5)+D.N≤x.index 2 := aDir ▸ dirOld
  have pos : y.index (header t+4)+D.N≤y.index (header t+5) := buf.live.apart
  have above : y.index (header t+5)≤x.index 2 :=
    Nat.le_trans (Nat.le_add_right _ _) ownersR
  have ownersL := Nat.le_trans pos above
  have labelStart : header t+8+D.N≤y.index (header t+4) := buf.directory.labels.1
  have labels := Nat.le_trans labelStart (Nat.le_trans (Nat.le_add_right _ _) ownersL)
  have highCache : 128≤y.index (header t+6) := Nat.le_trans guard (Nat.le_trans Hlarge cache)
  have highBand : 100≤limit D.u.n (x.index 2) := Nat.le_trans (by omega : 100≤x.index 2) Hlarge
  have bound : D.N≤64*width D.u.n*width D.u.n := by
    rw [Nat.mul_assoc,←Nat.pow_two,dim]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover D.u.n)
  refine ⟨⟨by omega,labels,ownersL,ownersR,?_,?_,highBand,h.arena.safe,v,
    ⟨Nat.le_trans (by decide : 100≤128) highCache,.inr cache⟩⟩,highCache,bound,?_⟩
  · omega
  · simpa [PortScanArena.key,dim] using keyOld
  · intro i h
    obtain ⟨q₀,q₁,q₂,q₃,q₄,q₅,q₆⟩ := layout
    exact ⟨.inl (by omega),by omega⟩

#print axioms space
end PortLaneColdSpace
