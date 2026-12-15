import PortChartGaugeTest

/-! The ordered donor WHILE loop stops on exactly the first true tight incidence. It leaves the chosen raw row and column in the Stencil rank-update registers. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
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
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Seek
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {q : Query P} {f : Nat→ParityPrice.Lex P}
variable [DecidableEq P] [Std.IsLinearOrder P]

def finish := block [.mov 30 36]
def body (t : Table) := scan t ;;ₚ choose finish skip
def cmd (t : Table) := loop (.le 36 30) (body t)
def fee (t : Table) (w len : Nat) := len*(charge t w+20)+1

theorem run (sc : Scalars P) (b : Live t u s x) (h : Ready u q x ys)
    (fit : ∀i∈ys,i<physical u.n) (ht : q.pivot<physical u.n)
    (has : ys.find? (q.hit s)=some r) :
    ∃ y, Runs sc u (cmd t) x y (fee t (width u.n) ys.length) ∧ Window x y ∧
      PortGauge.Inputs u q.mask q.rev (q.left r) (q.right r) y := by
  induction ys generalizing x with
  | nil => simp at has
  | cons i ys ih =>
    have start : ¬test x (.le 36 30) := by rw [test,h.stop,List.length_cons];omega
    obtain ⟨m,run,w,step,d,val⟩ := scanRun sc b h (fit _ List.mem_cons_self) ht
    have bank := w.bank h.bank
    rw [List.find?_cons] at has
    rw [List.length_cons,fee,Nat.succ_mul]
    by_cases e : q.hit s i=true
    · rw [e] at has
      change some i=some r at has
      have eq := Option.some.inj has
      subst r
      let y := setI m 30 (m.index 36)
      have f : Window m y := by
        refine ⟨?_,fun _ _ _=>rfl,rfl,rfl⟩
        intro j hj;unfold Fixed at hj;exact set_ne _ _ (by omega)
      have leave : Runs sc u finish m y 1 := straight sc u m [.mov 30 36]
      have yes := accept bank d val e leave skip
      have endQ : test y (.le 36 30) := by simp [test,y,setI,put]
      have stop := Runs.stop sc u endQ (body t)
      have full := Runs.again start (run.seq yes) stop
      have b' := f.bank bank
      exact ⟨y,full.mono (by omega),w.trans f,b'.bits,d.row,d.col,b'.rev,b'.zero⟩
    rw [Bool.eq_false_iff.mpr e] at has
    change ys.find? (q.hit s)=some r at has
    have no := decline bank d val e (Runs.skip sc u m) finish
    obtain ⟨y,part,f,o⟩ := ih (w.returned b).buffer (w.next h step)
      (fun j a=>fit _ (List.mem_cons_of_mem _ a)) has
    have full := Runs.again start (run.seq no) part
    exact ⟨y,full.mono (by unfold fee at *;omega),w.trans f,o⟩

#print axioms run
end Seek
end PortGauge

