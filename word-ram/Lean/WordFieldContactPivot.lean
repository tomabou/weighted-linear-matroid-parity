import WordFieldChartNative
import PortChartGaugeController

/-! The guarded field pivot at a positive-debt contact inherits no
legacy price instructions. Candidate selection is separately performed
by the native signed comparator; this block consumes the actual selected
numeric row and column and charges the physical rank update. -/
namespace WordRAM.FieldCPU.ContactPivot
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open FiveStore (eval)
open FiveBound (width)
open RollKernel (Recipe)
open PortClip (Live Returned)

set_option maxRecDepth 7800
set_option maxHeartbeats 1200000

theorem oriented_clean {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (r : Bool) :
    Clean (PortGauge.oriented a r) :=
  Clean.seq (Clean.lift (StencilPivotBuild.probe a.tab))
    (Clean.fork (fun _=>rfl) Clean.skip
      (Clean.seq (Clean.lift (StencilGaugeBuild.finish a.tab r)) (Clean.lift (PortDispatch.cmd a))))

theorem cmd_clean {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) : Clean (PortGauge.cmd a) :=
  Clean.fork (fun _=>rfl) (oriented_clean a false) (oriented_clean a true)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {b f k n ret d r : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {mask : Nat→Bool} {rev : Bool}

theorem native (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (sc : Scalars P) (H : File b) (weights : Ix b→Word b)
    (front back : List Native.Code)
    (live : Live a.tab u S x) (input : PortGauge.Inputs u mask rev d r x)
    (valid : PortGauge.Valid u.n S d r)
    (pre : Start (code (PortGauge.cmd a) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : ∀j≤1,Small b (n+PortGauge.amount a u.n j+2)) :
    ∃ (y : Ctrl F P) (S' : FiveStore.Store F) (j p : Nat),
      Run C ⟨image b C u,weights⟩ (code (PortGauge.cmd a) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) p ∧
      p≤PortGauge.amount a u.n j+3 ∧
      FiveStoreBudget.tick (width u.n) S (PortGauge.edit (eval S) mask rev d r)=some (S',j) ∧
      Returned a.tab u S' x y ∧
      Start (code (PortGauge.cmd a) front ret back) u (jump y ret) (n+PortGauge.amount a u.n j+2) := by
  obtain ⟨y,S',j,op,next,ended⟩ := PortGauge.run a sc live input valid
  have h := FiveStoreBudget.tick_spec next
  have money := h.2.1
  simp only [PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] at money
  have pos : 0<u.n := by have d1:=valid.1;unfold PortBill.physical at d1;omega
  have wp := FiveBound.width_pos pos
  have no : j*width u.n≤width u.n := by have s:=live.small; omega
  have j' : j≤1 := by
    by_cases q : j≤1
    · exact q
    have big := Nat.mul_le_mul_right (width u.n) (show 2≤j by omega)
    omega
  have fits : Small b (n+(PortGauge.amount a u.n j+2)) := by
    rw [←Nat.add_assoc]; exact room j j'
  obtain ⟨p,fee,done,actual⟩ := ChartNative.run C H weights front back ret (PortGauge.cmd a)
    (cmd_clean a) op pre fits
  refine ⟨y,S',j,p+1,actual,by omega,next,ended,?_⟩
  have grow (v : Nat) (le : v≤n+p) : v≤n+PortGauge.amount a u.n j+2 := by omega
  exact ⟨⟨by change ret≤_;omega,fun i=>grow _ (done.moves.2 i)⟩,
    grow _ done.prog,grow _ done.rows,grow _ done.pairs,grow _ done.columns⟩

#print axioms native
end WordRAM.FieldCPU.ContactPivot
