import PortChartGaugePolishContact

/-! Single uniform unary sequence writer for identity slot maps and even-only relabelling. Explicit assigned interval and no writes to residing metadata. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open Form (Patch)
def seed := block [.lit 31 0,.lit 32 0]
def actStep (k : Nat) := block [.save 27 32,.inc 27,.inc 31] ;;ₚ Replay.many 32 k
def sequence (k : Nat) := seed ;;ₚ loop (.le 21 31) (actStep k)

structure Wrote (x y : Ctrl F P) (J N i k : Nat) : Prop where
  patch : Patch x y J (J+N)
  limit : y.index 21=N
  ptr : y.index 27=J+i
  count : y.index 31=i
  value : y.index 32=i*k
  written : ∀ j<i, y.index (J+j)=j*k

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem seedRun (sc : Scalars P) (u : Input F P) (k : Nat)
    (limit : x.index 21=N) (ptr : x.index 27=J) :
    ∃ y,Runs sc u seed x y 2 ∧ Wrote x y J N 0 k := by
  let y := after sc x [.lit 31 0,.lit 32 0]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,limit,ptr,rfl,by simp [y,after,act,setI,put],?_⟩
  · intro i h _
    unfold Form.fixed at h
    simp [y,after,act,setI,put,show i≠31 by omega,show i≠32 by omega]
  intro j h;omega

theorem actStepRun (sc : Scalars P) (u : Input F P) (low : 49≤J)
    (step : Wrote x y J N i k) (hi : i<N) :
    ∃ z,Runs sc u (actStep k) y z (3+k) ∧ Wrote x z J N (i+1) k := by
  let v := after sc y [.save 27 32,.inc 27,.inc 31]
  let z := setI v 32 (v.index 32+k)
  have eq (j : Nat) (a : j≠J+i ∧ j≠27 ∧ j≠31 ∧ j≠32) : z.index j=y.index j := by
    simp only [z,v,after,act]
    rw [step.ptr]
    repeat rw [set_ne _ _ (by omega)]
  have addr := step.ptr
  have cur := step.count
  have value := step.value
  refine ⟨z,(straight sc u y [.save 27 32,.inc 27,.inc 31]).seq (Replay.manyRun sc u v 32 k),
    ⟨?_,step.patch.field,step.patch.val,step.patch.result⟩,
    (eq _ (by omega)).trans step.limit,?_,?_,?_,?_⟩
  · intro j h a
    exact (eq _ (by unfold Form.fixed at h;omega)).trans (step.patch.ix _ h a)
  · simp [z,v,after,act,setI,put,addr,show 27≠J+i by omega,Nat.add_assoc]
  · simp [z,v,after,act,setI,put,addr,cur,show 31≠J+i by omega]
  · simp [z,v,after,act,setI,put,addr,value,show 32≠J+i by omega,Nat.succ_mul]
  intro j hj
  by_cases e : j=i
  · subst j
    simp [z,v,after,act,setI,put,addr,value,show J+i≠27 by omega,show J+i≠31 by omega,show J+i≠32 by omega]
  exact (eq _ (by omega)).trans (step.written _ (by omega))

theorem sequenceRun (sc : Scalars P) (u : Input F P) (k : Nat)
    (limit : x.index 21=N) (ptr : x.index 27=J) (lo : 49≤J) :
    ∃ y,Runs sc u (sequence k) x y (2+(N*(3+k+2)+1)) ∧ Wrote x y J N N k := by
  obtain ⟨v,r,h⟩ := seedRun sc u k limit ptr
  have go : ∃ y,Runs sc u (loop (.le 21 31) (actStep k)) v y (N*(3+k+2)+1) ∧ Wrote x y J N N k := by
    apply iterate (n:=N) (k:=3+k) (d:=.le 21 31) (body:=actStep k)
      (fun i y=>Wrote x y J N i k)
    · exact h
    · intro i hi y step
      exact ⟨by rw [test,step.limit,step.count];omega,actStepRun sc u lo step hi⟩
    intro y z
    rw [test,z.limit,z.count];omega
  obtain ⟨y,p,a⟩ := go
  exact ⟨y,r.seq p,a⟩

#print axioms sequenceRun
end Polish
end PortGauge
