import WordRosterCapacity
import WordAuditRate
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

theorem layer (r w m g : Nat) (g₁ : 1≤g) (w₁ : 1≤w)
    (rw₀ : r≤w) (w₂ : w≤2*g) (m₂ : m≤20*g) :
    Dynamic.fee r w m 3≤3100*(g*w) ∧ Dynamic.fee r w m 2≤3100*(g*w) :=by
  have positive : 1≤g*w:=Nat.mul_pos g₁ w₁
  have aux (d : Nat) (small : d≤3000*g) : r*d≤3000*(g*w):=by
    apply Nat.le_trans (Nat.mul_le_mul rw₀ small)
    rw [Nat.mul_left_comm, Nat.mul_comm w]
  constructor
  · have e:=aux (layerCost w m 3+3) (by
      unfold layerCost offFee diagFee entryFee quadCost digitFee; omega)
    unfold Dynamic.fee Linear.primFee insertCost;omega
  have e:=aux (layerCost w m 2+3) (by
    unfold layerCost offFee diagFee entryFee quadCost digitFee; omega)
  unfold Dynamic.fee Linear.primFee insertCost;omega

theorem unitRates (r w g k m : Nat) (g₁ : 1≤g) (w₁ : 1≤w)
    (rw₀ : r≤w) (w₂ : w≤2*g) (k₂ : k≤3*g) (m₂ : m≤20*g) :
    WordRoll.Buckets.rate r w k m≤5400*(g*w) ∧ Repack.Active.Batch.rate r w m≤5400*(g*w) :=by
  have high : g≤g*w:=Nat.le_mul_of_pos_right _ w₁
  obtain ⟨u,v⟩:=layer _ _ _ _ g₁ w₁ rw₀ w₂ m₂
  unfold WordRoll.Buckets.rate Repack.Active.Batch.rate;omega

theorem activeRate (r w g a : Nat) (g₁ : 1≤g) (w₁ : 1≤w)
    (rw₀ : r≤w) (w₂ : w≤2*g) (a₂ : a≤6*g) :
    Repack.Active.fee r (a+1) w≤4000*(g*g*w) :=by
  have p:=Nat.le_mul_of_pos_right g g₁
  have q:=Nat.le_mul_of_pos_right (g*g) w₁
  have z:=Nat.mul_le_mul (show a+1≤7*g by omega) (show 28+29*w+32*(a+1)≤310*g by omega)
  rw [show 7*g*(310*g)=2170*(g*g) by ring] at z
  have big:=Nat.mul_le_mul rw₀ (show 28+(a+1)*(28+29*w+32*(a+1))≤2200*(g*g) by omega)
  rw [Nat.mul_left_comm w 2200,Nat.mul_comm w (g*g)] at big
  unfold Repack.Active.fee;omega

#print axioms layer
#print axioms unitRates
#print axioms activeRate
end WordRAM.FieldCPU.Gift

