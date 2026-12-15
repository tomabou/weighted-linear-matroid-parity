import WordRosterFees
import WordRosterRelay
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

open WordAudit (blockWidth blockCount blockDims)
open WordRoll.Buckets (rate)

open WordRoll.Buckets (freeBound)

theorem rollingRate (r w g k a : Nat) (g₁ : 1≤g) (w₁ : 1≤w)
    (rw₀ : r≤w) (w₂ : w≤2*g) (k₂ : k≤3*g) (a₂ : a≤6*g) :
    freeBound g k r w a≤60000*(g*g*w) :=by
  have p:=Nat.le_mul_of_pos_right g g₁
  have q:=Nat.le_mul_of_pos_right (g*g) w₁
  have t:=Nat.mul_le_mul_right w p
  have freeze (l : Nat) (lim : l≤7*g) : Repack.Strip.charge r l≤67*(g*g*w):=by
    have z:=Nat.mul_le_mul rw₀ (show 4+l*8+3≤63*g by omega)
    rw [Nat.mul_left_comm w 63,Nat.mul_comm w g] at z
    unfold Repack.Strip.charge;omega
  have f₁:=freeze w (by omega)
  have f₂:=freeze (a+1) (by omega)
  have first:=Nat.mul_le_mul_left g (unitRates r w g k (a+1+g) g₁ w₁ rw₀ w₂ k₂ (by omega)).1
  have second:=Nat.mul_le_mul k₂ (unitRates r w g k (a+1+g+k) g₁ w₁ rw₀ w₂ k₂ (by omega)).1
  have third:=Nat.mul_le_mul a₂ (unitRates r w g k (a+1+g+k+a) g₁ w₁ rw₀ w₂ k₂ (by omega)).2
  rw [show g*(5400*(g*w))=5400*(g*g*w) by ring] at first
  rw [show 3*g*(5400*(g*w))=16200*(g*g*w) by ring] at second
  rw [show 6*g*(5400*(g*w))=32400*(g*g*w) by ring] at third
  unfold freeBound Repack.Strip.fee WordRoll.Buckets.bound WordRoll.Buckets.toll
  omega

theorem tollBound (en : Enabled T sc u (contactAt c).x) (busy : 0<(after c).debt u) :
    toll u c (blockCount (grand u)) (blockWidth (grand u))≤
      340000*(grand u*grand u*blockWidth (grand u)):=by
  let g:=grand u
  let s:=blockWidth g
  let r:=blockCount g
  let k:=cuts (contactAt c).x.harvest
  let a:=remaining (contactAt c).x.harvest u
  have g₁ : 1≤g:=by have:=en.big;unfold g grand;omega
  have n₂ : u.n≤2*g:=by unfold g grand Input.n ParityPriceDigits.count;omega
  have re:=en.reached.renew busy
  obtain ⟨ready,_,_,_,_,act⟩:=re.authorized
  have dim : (axes (after c)).length≤6*g:=(ready.state.bounded act).2
  have a₂ : a≤6*g:=by unfold a;rw [Carry.lengths];exact dim
  have k₂ : k≤3*g:=by unfold a remaining at a₂;unfold k cuts;omega
  obtain ⟨s₁,rs,_,_⟩:=blockDims g₁
  have s₂ : s≤2*g:=by have:=Nat.sqrt_le_self g;unfold s blockWidth;omega
  have f:=rollingRate r s g k a g₁ s₁ rs s₂ k₂ a₂
  have q:=activeRate r s g _ g₁ s₁ rs s₂ dim
  have p:=Nat.mul_le_mul n₂ n₂
  rw [show 2*g*(2*g)=4*(g*g) by ring] at p
  have :=Nat.le_mul_of_pos_right (g*g) s₁
  have large:=Nat.mul_pos (Nat.mul_pos g₁ g₁) s₁
  change 68000*(u.n*u.n)+(134+Repack.Active.fee r ((axes (after c)).length+1) s)+
    freeBound g k r s a≤340000*(g*g*s)
  unfold s at *
  omega

#print axioms rollingRate
#print axioms tollBound
end WordRAM.FieldCPU.Gift

