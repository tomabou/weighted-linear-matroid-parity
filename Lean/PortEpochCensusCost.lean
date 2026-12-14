import PortEpochCensusRead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Census
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Reroll (Quiet loReg hiReg control)
open PortGauge.Form (Raw)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityDefect (defect single)
open PortController (grand span)
open PortChart.Exit (graph Harvest rack)
open PortGauge.Trim (Region)
open ParityPriceDigits (count)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {X N i j k l H G : Nat}
    {rs : List Nat} {u : Input F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem startRun (sc : Scalars P) (u : Input F P) {d : PortPivot.Bid}
    (b : Manifest t u d x) (dim : x.index (header t)=physical u.n)
    (raw : Raw x X rs) (high : 49≤X)
    (key : x.index (control t u.n+7)=X)
    (last : x.index (control t u.n+8)=X+rs.length) :
    ∃y,Runs sc u (prepare t) x y (physical u.n*62+4*u.m+21) ∧ Flat x y ∧
      Track y (header t) (physical u.n) X (grand u) 0 rs := by
  have hi:=StencilPivotWindow.ceiling t
  obtain ⟨p,r,g,grand₀⟩:=measureRun sc u b dim
  obtain ⟨q,a,v,ct,dst⟩:=slideRun sc u (by omega : 49≤header t) ((g.same _ (by omega)).trans dim) 15 44
  have old:=thenFlat g v
  have ptr:q.index 35=control t u.n+7:=by rw [dst,PortGauge.Reroll.controlEq];omega
  have floor:=PortGauge.Reroll.controlFloor t u.n
  let y:=after sc q [.get 14 35,.inc 35,.get 15 35,.lit 10 0,.lit 12 0,.lit 17 0,.lit 28 0]
  have prep:Runs sc u start q y 7:=straight sc u q
    [.get 14 35,.inc 35,.get 15 35,.lit 10 0,.lit 12 0,.lit 17 0,.lit 28 0]
  have k : Flat q y:=by
    refine ⟨?_,rfl,rfl,rfl⟩;intro i z
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  have all:=thenFlat old k
  refine ⟨y,((r.seq a).seq prep).mono (by omega),all,rawMove raw high all,rfl,
    (all.same _ (by omega)).trans dim,?_,?_,rfl,?_,rfl,?_⟩
  · change q.index (q.index 35)=_
    rw [ptr,old.same _ (by omega),key]
  · let w:=after sc q [.get 14 35,.inc 35]
    have m:w.index 35=control t u.n+8:=congrArg (·+1) ptr
    change w.index (w.index 35)=_
    rw [m]
    simp only [w,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact (old.same _ (by omega)).trans last
  · exact ct.trans grand₀
  change (0:Nat)=0 ↔ _
  exact ⟨fun _ i a=>False.elim (Nat.not_lt_zero _ a),fun _=>rfl⟩

theorem cap (u : Input F P) (even : u.m%2=0) (legal : u.Legal) : 2*grand u≤physical u.n:=by
  have m:=legal.2.1
  rw [PortController.totalColumns u even]
  unfold span physical
  omega

theorem price (u : Input F P) (even : u.m%2=0) (legal : u.Legal) (small : k≤physical u.n) :
    physical u.n*62+4*u.m+21+(grand u*(14*k+22+2)+1)+2≤130*(physical u.n*physical u.n) := by
  have le:=cap u even legal
  have m:=legal.2.1
  have p := legal.1
  have h : 0<physical u.n:=by unfold physical;omega
  have l : u.m≤physical u.n:=by unfold physical;omega
  have n:=Nat.le_mul_of_pos_right (physical u.n) h
  have j:=Nat.mul_le_mul (show grand u≤physical u.n by omega)
    (show 14*k+22+2≤14*physical u.n+24 by omega)
  rw [Nat.mul_add (physical u.n),Nat.mul_left_comm,Nat.mul_comm (physical u.n) 24] at j
  omega

#print axioms startRun
#print axioms price
end PortEpoch.Census

