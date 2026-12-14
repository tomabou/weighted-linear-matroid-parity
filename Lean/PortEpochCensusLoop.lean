import PortEpochCensusPair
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


def scan (H : Nat) := loop (.le 16 17) (one H)
def Whole (rs : List Nat) (j : Nat) := ∀k<j,bit rs (2*k+1)=bit rs (2*k)

structure Track (x : Ctrl F P) (H N X G j : Nat) (rs : List Nat) : Prop where
  raw : Raw x X rs
  index : x.index 28=2*j
  dim : x.index H=N
  start : x.index 14=X
  stop : x.index 15=X+rs.length
  zero : x.index 12=0
  count : x.index 16=G
  done : x.index 17=j
  matchAll : x.index 10=0 ↔ Whole rs j

theorem oneRun (sc : Scalars P) (u : Input F P) (a : Track x H N X G j rs)
    (lo : 49≤X) (head : 49≤H) (cap : 2*G≤N) (next : j<G) :
    ∃y,Runs sc u (one H) x y (14*rs.length+22) ∧ Flat x y ∧ Track y H N X G (j+1) rs := by
  obtain ⟨p,a₁,b,c,d,e⟩:=doubleRun sc u a.raw lo head a.index a.dim (by omega) a.start a.stop
  obtain ⟨q,a₂,b',c'⟩:=judgeRun sc u p
  let y:=setI (setI q 28 (q.index 28+1)) 17 (q.index 17+1)
  have step : Runs sc u (block [.inc 28,.inc 17]) q y 2:=straight sc u q _
  have keep : ∀k,k<10 ∨ 10<k ∧ k<17 ∨ 34<k → y.index k=x.index k:=by
    intro k h
    unfold y
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),b'.same _ (by omega),b.same _ (by omega)]
  have f : Flat x y:=⟨fun _ h=>keep _ (by omega),b'.field.trans b.field,b'.val.trans b.val,
    b'.res.trans b.res⟩
  refine ⟨_,((a₁.seq a₂).seq step).mono (by omega),f,rawMove a.raw lo f,?_,
    (keep _ (by omega)).trans a.dim,(keep _ (by decide)).trans a.start,(keep _ (by decide)).trans a.stop,
    (keep _ (by decide)).trans a.zero,(keep _ (by decide)).trans a.count,?_,?_⟩
  · change q.index 28+1=_
    rw [b'.same _ (by decide),c];omega
  · change q.index 17+1=_
    rw [b'.same _ (by decide),b.same _ (by decide),a.done]
  change q.index 10=0 ↔ _
  rw [c',b.same 10 (by decide),a.matchAll,e,d]
  constructor
  · rintro ⟨old,hd⟩ k hk
    by_cases e:k=j
    · rwa [e]
    exact old k (by omega)
  intro h
  exact ⟨fun k hk=>h _ (by omega),h _ (by omega)⟩

theorem scanRun (sc : Scalars P) (u : Input F P) (a : Track x H N X G 0 rs)
    (lo : 49≤X) (head : 49≤H) (cap : 2*G≤N) :
    ∃y,Runs sc u (scan H) x y (G*(14*rs.length+22+2)+1) ∧ Flat x y ∧
        (test y (.le 10 12) ↔ Whole rs G) := by
  let I := fun j (y : Ctrl F P)=>Flat x y ∧ Track y H N X G j rs
  have st : I 0 x:=⟨Untouched.refl _ _ _,a⟩
  have step : ∀j,j<G→∀y,I j y→¬test y (.le 16 17) ∧ ∃z,Runs sc u (one H) y z
      (14*rs.length+22) ∧ I (j+1) z := by
    intro j b y h
    obtain ⟨z,r,f,v⟩:=oneRun sc u h.2 lo head cap b
    exact ⟨by rw [test,h.2.count,h.2.done];omega,z,r,thenFlat h.1 f,v⟩
  have stop : ∀y,I G y→test y (.le 16 17):=by
    intro y h
    rw [test,h.2.count,h.2.done]
    exact Nat.le_refl _
  obtain ⟨y,r,h,v⟩:=PortChart.iterate I st step stop
  exact ⟨y,r,h,by rw [test,v.zero,Nat.le_zero,v.matchAll]⟩

#print axioms oneRun
#print axioms scanRun
end PortEpoch.Census

