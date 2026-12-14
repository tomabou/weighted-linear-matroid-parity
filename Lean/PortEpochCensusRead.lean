import PortEpochCensusProof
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


def slide (H delta k : Nat) := block [.lit 35 (H+delta)] ;;ₚ hop 35 H k
def readMeta := block [.get 16 35,.inc 35,.inc 35,.inc 35,.inc 35,.get 18 35]
def measure (t : Table) := slide (header t) 11 12 ;;ₚ readMeta ;;ₚ hop 16 18 1
def start := block [.get 14 35,.inc 35,.get 15 35,.lit 10 0,.lit 12 0,.lit 17 0,.lit 28 0]
def prepare (t : Table) := (measure t ;;ₚ slide (header t) 15 44) ;;ₚ start
def census (t : Table) := prepare t ;;ₚ scan (header t)

theorem slideRun (sc : Scalars P) (u : Input F P) (head:49≤H) (dim:x.index H=N) (d k : Nat) :
    ∃y,Runs sc u (slide H d k) x y (N*(k+3)+3) ∧ Flat x y ∧ y.index 16=x.index 16 ∧
      y.index 35=H+d+N*k := by
  let m:=setI x 35 (H+d)
  let y:=jumped m 35 k (m.index H)
  have dim₁:m.index H=N:=(set_ne _ _ (by omega : H≠35)).trans dim
  have f : ∀ i,i≠11→i≠35→y.index i=x.index i:=by
    intro i a b
    unfold y jumped m
    rw [set_ne _ _ a,set_ne _ _ b,set_ne _ _ b]
  have r : Runs sc u (block [.lit 35 (H+d)]) x m 1:=straight sc u x _
  have r₁:=hopRun sc u m 35 H k (by omega) (by decide) (by omega)
  refine ⟨y,(r.seq r₁).mono (by rw [dim₁];omega),
    ⟨fun _ h=>f _ (by omega) (by omega),rfl,rfl,rfl⟩,f _ (by decide) (by decide),?_⟩
  unfold y jumped
  rw [set_ne _ _ (by decide : 35≠11),set_eq,dim₁]
  rfl

theorem measureRun (sc : Scalars P) (u : Input F P) {d : PortPivot.Bid}
    (b : Manifest t u d x) (dim : x.index (header t)=physical u.n) :
    ∃y,Runs sc u (measure t) x y (physical u.n*15+4*u.m+11) ∧
      Flat x y ∧ y.index 16=grand u := by
  have hi:=StencilPivotWindow.ceiling t
  obtain ⟨p,j,f,_,pos⟩:=slideRun sc u (by omega : 49≤header t) dim 11 12
  have loc:p.index 35=archive t u.n+1:=by rw [pos,archive,physical];omega
  have k:49≤archive t u.n:=by unfold archive;omega
  let m:=after sc p [.get 16 35,.inc 35,.inc 35,.inc 35,.inc 35,.get 18 35]
  have md : Runs sc u readMeta p m 6:=straight sc u p [.get 16 35,.inc 35,.inc 35,.inc 35,.inc 35,.get 18 35]
  have g : Flat p m:=by
    refine ⟨?_,rfl,rfl,rfl⟩;intro a ha
    simp only [m,after,act];repeat rw [set_ne _ _ (by omega)]
  have left : m.index 16=count u:=by
    change p.index (p.index 35)=_
    rw [loc,f.same _ (by omega),b.pairs]
  have right : m.index 18=u.m:=by
    let w:=after sc p [.get 16 35,.inc 35,.inc 35,.inc 35,.inc 35]
    have dst:w.index 35=archive t u.n+5:=by
      change p.index 35+1+1+1+1=_
      omega
    change w.index (w.index 35)=_
    rw [dst]
    simp only [w,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact (f.same _ (by omega)).trans b.rank
  have c:=hopRun sc u m 16 18 1 (by decide) (by decide) (by decide)
  have v : Flat m (jumped m 16 1 (m.index 18)):=by
    refine ⟨?_,rfl,rfl,rfl⟩;intro i h
    unfold jumped;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  refine ⟨_,((j.seq md).seq c).mono (by rw [right];omega),thenFlat (thenFlat f g) v,?_⟩
  rw [jumped,set_ne _ _ (by decide : 16≠11),set_eq,left,right,Nat.mul_one]
  rfl

#print axioms slideRun
#print axioms measureRun
end PortEpoch.Census

