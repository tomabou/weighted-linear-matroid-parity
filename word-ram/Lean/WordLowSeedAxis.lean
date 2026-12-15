import WordLowSeedScan
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

def center (J : Job F P) (launch : Bool) (j : Nat) := if launch then lim J.u+j else j
def axis (J : Job F P) (launch odd : Bool) (j : Nat) :=
  2*center J launch j + (if odd then 1 else 0)
def liveCount (J : Job F P) (launch : Bool) := if launch then J.u.m else lim J.u

def polarity (J : Job F P) (launch odd : Bool) (j : Nat) : Int :=
  if launch then
    if odd then 1 else if j=J.d.top then 1 else if j=J.d.mate then 1 else -1
  else if j=J.d.line then -1 else 1
def heading (J : Job F P) (j : Nat) := ((lastAt J j J.u.m).map (toward J j)).getD 0
def direction (J : Job F P) (launch odd : Bool) (j : Nat) : Int :=
  if launch then if odd then -1 else 1
  else if odd then -heading J j else heading J j
def backup (J : Job F P) (launch : Bool) (j : Nat) :=
  lim J.u+(if launch then 0 else PortPivot.gate J.u j)

variable {launch odd : Bool}

theorem ltCenter (hj : j<liveCount J launch) : center J launch j<grand J.u := by
  unfold liveCount center lim grand at *
  split at hj <;> split <;> first | contradiction | omega

theorem divided : axis J launch odd j / 2 = center J launch j := by
  unfold axis;split <;>omega

theorem axisLt (hj : j<liveCount J launch) : axis J launch odd j<span J.u := by
  have := ltCenter hj
  have := totalColumns J.u J.even
  unfold axis;split <;>omega

theorem isRaw (hj : j<liveCount J launch) :
    raw J (axis J launch odd j) ↔ launch=false := by
  unfold raw;rw [divided]
  cases launch <;> simp [center,lim,liveCount] at * <;>omega

theorem polarity_eq (hj : j<liveCount J launch) :
    sign J (axis J launch odd j) = polarity J launch odd j := by
  cases launch
  · obtain ⟨a,b⟩ := ordinary_member J.even J.offer (j:=j) hj
    cases odd <;>simp [axis,center,sign,polarity,a,b]
  have bound := bounds J.even
  obtain ⟨a,b⟩ := launch_member J.even J.offer (i:=j) hj
  have eq : 2*center J true j = SinglePortStart.root J.u j := by
    simp only [center,lim,ite_true,SinglePortStart.root];omega
  cases odd
  · simp only [axis,eq,Bool.false_eq_true,ite_false,Nat.add_zero,sign,polarity,ite_true,a]
    unfold SinglePortStart.root;repeat' first|split|omega
  simp [axis,eq,sign,polarity,b]

theorem direction_eq (hj : j<liveCount J launch) :
    swung J (axis J launch odd j) = direction J launch odd j := by
  unfold swung; rw [divided]
  cases launch
  · rw [ite_eq_left ((isRaw hj).mpr rfl)]
    have h := last_spec (Live J.u j) J.u.m
    simp only [axis,direction,heading,center,Bool.false_eq_true,ite_false,lastAt,PortPivot.started,
      PortPivot.lead,PortPivot.gate,PortPivot.sender]
    cases e : PortPivot.last (Live J.u j) J.u.m with
    | none =>
      rw [e] at h
      have n : ¬Live J.u j 0 := h _ J.legal.1
      simp [n]
    | some i =>
      rw [e] at h
      have y : Live J.u j i := h.2.1
      simp only [Option.getD_some,Option.map_some,toward,accept,y,true_and]
      by_cases y₁ : gap J.u J.x i j ≤ PortLaunch.stamp J
      · cases odd <;> simp only [Bool.false_eq_true,ite_false,ite_true,y₁] <;>repeat' first|split|omega|contradiction
      cases odd <;>simp [y₁]
  rw [ite_eq_right (by rw [isRaw hj];decide)]
  cases odd <;>simp only [axis,direction,Bool.false_eq_true,ite_false,ite_true] <;>split <;>omega

theorem noGate (hj : lim J.u≤j) : PortPivot.gate J.u j=0 := by
  have p := last_spec (Live J.u j) J.u.m
  unfold PortPivot.gate PortPivot.sender
  cases e : PortPivot.last (Live J.u j) J.u.m with
  | none => rfl
  | some r =>
    rw [e] at p
    have lr : r<J.u.m := p.1
    have hit : Live J.u j r := p.2.1
    have eq := bounds J.even
    unfold lim at hj
    simp [Live,PortPivot.X,PortPivot.Y,ParityPad.matrix,lr,show ¬2*j<J.u.n by omega,
       show ¬2*j+1<J.u.n by omega,show r+J.u.n≠2*j by omega,show r+J.u.n≠2*j+1 by omega] at hit

theorem gate_eq : gate J (axis J launch odd j)=backup J launch j := by
  unfold gate;rw [divided]
  cases launch
  · rfl
  simp only [center,backup,ite_true,noGate (Nat.le_add_right (lim J.u) j)]

theorem narrow (hj : j<liveCount J launch) :
    -1≤direction J launch odd j ∧ direction J launch odd j≤1 ∧
    (polarity J launch odd j= -1 ∨ polarity J launch odd j=1) := by
  rw [←direction_eq hj,←polarity_eq hj]
  unfold swung sign;repeat' first|split|decide|omega

#print axioms polarity_eq
#print axioms direction_eq
#print axioms gate_eq
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
