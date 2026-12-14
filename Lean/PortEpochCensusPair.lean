import PortEpochCensus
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


def between := block [.mov 34 32,.inc 28]
def double (H : Nat) := hit H ;;ₚ between ;;ₚ hit H
def judge := equal 32 34 skip (block [.lit 10 1])
def one (H : Nat) := (double H ;;ₚ judge) ;;ₚ block [.inc 28,.inc 17]

theorem rawMove (raw : Raw x X rs) (lo : 49≤X) (f : Flat x y) : Raw y X rs := by
  induction rs generalizing X with
  | nil => trivial
  | cons i rs ih =>
    exact ⟨(f.same _ (by omega)).trans raw.1,ih raw.2 (by omega)⟩

theorem doubleRun (sc : Scalars P) (u : Input F P)
    (raw : Raw x X rs) (lo : 49≤X) (head : 49≤H) (idx : x.index 28=i)
    (dim : x.index H=N) (small : i+1<N) (start : x.index 14=X) (stop : x.index 15=X+rs.length) :
    ∃y,Runs sc u (double H) x y (14*rs.length+16) ∧ Untouched x y 28 34 ∧
      y.index 28=i+1 ∧ y.index 34=bit rs i ∧ y.index 32=bit rs (i+1) := by
  obtain ⟨p,a,b,c⟩:=hitRun sc u raw lo head idx dim (by omega) start stop
  let q:=setI (setI p 34 (p.index 32)) 28 (p.index 28+1)
  have run : Runs sc u between p q 2 := straight sc u p [.mov 34 32,.inc 28]
  have safe : Untouched x q 28 34 := by
    refine ⟨?_,b.field,b.val,b.res⟩
    intro k hk
    unfold q;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),b.same _ (by omega)]
  have flat : Flat x q:=⟨fun _ h=>safe.same _ (by omega),safe.field,safe.val,safe.res⟩
  have pos:q.index 28=i+1:=congrArg (·+1) ((b.same _ (by decide)).trans idx)
  obtain ⟨y,a',b',c'⟩:=hitRun sc u (rawMove raw lo flat) lo head pos
    ((safe.same _ (by omega)).trans dim) small ((safe.same _ (by decide)).trans start)
      ((safe.same _ (by decide)).trans stop)
  refine ⟨_,((a.seq run).seq a').mono (by omega),
    ⟨fun _ h=>(b'.same _ (by omega)).trans (safe.same _ h),b'.field.trans safe.field,
      b'.val.trans safe.val,b'.res.trans safe.res⟩,
    (b'.same _ (by decide)).trans pos,(b'.same _ (by decide)).trans ?_,c'⟩
  exact c

theorem judgeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃y,Runs sc u judge x y 4 ∧ Untouched x y 10 10 ∧
      (y.index 10=0 ↔ x.index 10=0 ∧ x.index 32=x.index 34) := by
  by_cases e:x.index 32=x.index 34
  · exact ⟨_,(Runs.eq e (Runs.skip sc u x) (block [.lit 10 1])).mono (by omega),
      Untouched.refl _ _ _,by simp [e]⟩
  refine ⟨_,Runs.ne e (straight sc u x [.lit 10 1]) skip,
    ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
  change (1:Nat)=0 ↔ _
  simp [e]

#print axioms doubleRun
#print axioms judgeRun
end PortEpoch.Census

