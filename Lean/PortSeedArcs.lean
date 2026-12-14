import PortSeedBare
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One-time unary address compilation for the old matching stream.
The same two pointers can then be reused at every gate. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortChart.Replay (hop jumped hopRun)

structure Line (b e : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,(k<11 ∨ 14<k) → k≠46 → k<b ∨ e≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Line.trans (f : Line b d x y) (g : Line d r y z) (l : b≤d) (h : d≤r) :
    Line b r x z := ⟨fun k a c w=>(g.keep k a c (by omega)).trans (f.keep k a c (by omega)),
      g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩

theorem Line.refl (x : Ctrl F P) : Line b b x x := ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩

def address := (block [.get 14 12,.mov 13 27] ;;ₚ hop 13 14 1) ;;ₚ
  block [.save 46 13,.inc 46,.inc 12]
def stream := loop (.le 15 12) (address ;;ₚ address)
def streamFee (N L : Nat) := L*(8*N+16)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem addressRun (sc : Scalars P) (u : Input F P) (lo : 49≤b)
    (first : x.index 12=d) (dst : x.index 46=b)
    (mask : x.index 27=M) (src : x.index d=i) :
    ∃ y, Runs sc u address x y (4*i+7) ∧ Line b (b+1) x y ∧
      y.index b=M+i ∧ y.index 12=d+1 ∧ y.index 46=b+1 := by
  let a := after sc x [.get 14 12,.mov 13 27]
  have a14 : a.index 14=i := by simp [a,after,act,setI,put,first,src]
  have a13 : a.index 13=M := mask
  let z := jumped a 13 1 (a.index 14)
  have p : Runs sc u (hop 13 14 1) a z (4*i+2) :=
    (hopRun sc u a 13 14 1 (by decide) (by decide) (by decide)).mono (by omega)
  have z13 : z.index 13=M+i := by rw [show z.index 13=a.index 13+a.index 14*1 from rfl,a13,a14,Nat.mul_one]
  have z46 : z.index 46=b := dst
  have z12 : z.index 12=d := first
  let y := after sc z [.save 46 13,.inc 46,.inc 12]
  refine ⟨y,(((straight sc u x [.get 14 12,.mov 13 27]).seq p).seq
    (straight sc u z [.save 46 13,.inc 46,.inc 12])).mono ?_,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · change 2+(4*i+2)+3≤_;omega
  · intro k r c w
    have g : k≠b := by omega
    simp only [y,after,act,z46]
    repeat rw [set_ne _ _ (by omega)]
    simp only [z,jumped,a,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · simp [y,after,act,setI,put,z46,z13,show b≠46 by omega,show b≠12 by omega]
  · simp [y,after,act,setI,put,z46,z12,show 12≠b by omega]
  · simp [y,after,act,setI,put,z46,show 46≠b by omega]

#print axioms addressRun
end Seed
end PortTwin
