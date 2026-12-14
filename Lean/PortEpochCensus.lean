import PortChartGaugeMembership
import PortEpochMarkedLayout
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Detect actual split lines on a post-exchange chart by two physical row lookups
per real pair. No persistent deficit counter, address advice or basis oracle. -/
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

abbrev Flat (x y : Ctrl F P) := Untouched x y 10 36

theorem thenFlat (a : Flat x y) (b : Flat y z) : Flat x z :=
  ⟨fun _ h=>(b.same _ h).trans (a.same _ h),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem widen (a : Quiet x y) : Flat x y :=
  ⟨fun _ h=>a.same _ (by omega),a.field,a.val,a.res⟩

def pulse (H : Nat) := block [.mov 29 14,.mov 31 H] ;;ₚ PortGauge.Reroll.search true
def hit (H : Nat) := pulse H ;;ₚ equal 31 H (block [.lit 32 0]) (block [.lit 32 1])

def bit (xs : List Nat) (i : Nat) := if i∈xs then 1 else 0

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem hitRun (sc : Scalars P) (u : Input F P)
    (raw : Raw x X rs) (lo : 49≤X) (head : 49≤H) (idx : x.index 28=i)
    (dim : x.index H=N) (small : i<N) (start : x.index 14=X) (stop : x.index 15=X+rs.length) :
    ∃y,Runs sc u (hit H) x y (7*rs.length+7) ∧ Quiet x y ∧ y.index 32=bit rs i := by
  let b:=after sc x [.mov 29 14,.mov 31 H]
  have f : Quiet x b:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro p hp
    simp only [b,after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have st : Runs sc u (block [.mov 29 14,.mov 31 H]) x b 2:=straight sc u x [.mov 29 14,.mov 31 H]
  obtain ⟨m,q,g,w⟩:=PortGauge.Reroll.searchRun sc u true (raw.keep (f.patch 0 0) lo (by omega)) lo
    ((f.same _ (by decide)).trans idx) (show b.index 29=X from start) stop
  have a : m.index H=N:=((f.link g).same _ (by omega)).trans dim
  have d : b.index 31=N:=by
    change (setI x 29 (x.index 14)).index H=N
    rw [set_ne _ _ (by omega : H≠29),dim]
  by_cases h:i∈rs
  · have bad : m.index 31≠m.index H:=by rw [w,if_pos h,a];omega
    have l : Quiet m (setI m 32 1):=⟨fun _ e=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
    exact ⟨_,((st.seq q).seq (Runs.ne bad (straight sc u m [.lit 32 1]) (block [.lit 32 0]))).mono
      (by change 2+(7*rs.length+1)+(1+3)≤_;omega),(f.link g).link l,
      by rw [bit,if_pos h];rfl⟩
  have yes : m.index 31=m.index H:=by rw [w,if_neg h,a,d]
  have l : Quiet m (setI m 32 0):=⟨fun _ e=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  exact ⟨_,((st.seq q).seq (Runs.eq yes (straight sc u m [.lit 32 0]) (block [.lit 32 1]))).mono
    (by change 2+(7*rs.length+1)+(1+2)≤_;omega),(f.link g).link l,
    by rw [bit,if_neg h];rfl⟩

#print axioms hitRun
end PortEpoch.Census

