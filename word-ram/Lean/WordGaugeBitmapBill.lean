import WordGaugeBitmapNative
import WordGaugeDeckStow
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)


theorem sizeRoom (T:TensorBlocks.Table) (legal:u.Legal) :
    limit T u≤directory T u.n+12*physical u.n:=by
  have lm:=legal.2.1
  have pos:=legal.1
  unfold limit queueBase PortChart.flags PortChart.archive ParityPriceDigits.count directory physical
  unfold Input.n at lm ⊢
  omega

theorem extent (legal:u.Legal)
    (height:directory T u.n+physical u.n*physical u.n≤X.ix (header T+1)):
    limit T u≤X.ix (header T+1):=by
  have l:12≤physical u.n:=by have:=legal.2.1;have:=legal.1;unfold physical;omega
  exact Nat.le_trans (sizeRoom T legal)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (physical u.n) l) _) height)

theorem Outside.upper (legal:u.Legal)
    (a:directory T u.n+12*physical u.n≤i):Outside T u i:=by
  have w:=sizeRoom T legal
  have:=ptrLow T u
  have p:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  unfold Outside
  unfold directory limit at *
  omega

theorem Outside.kept {Y:RollCode.Tape F} (legal:u.Legal)
    (e:∀i,Outside T u i→Y.ix i=X.ix i)
    (saved:Seal.kept (directory T u.n) (physical u.n) u X):
    Seal.kept (directory T u.n) (physical u.n) u Y:=by
  unfold Seal.kept
  rw [e _ (Outside.upper legal (by unfold Seal.slot;omega)),
      e _ (Outside.upper legal (by unfold Seal.slot;omega))]
  exact saved

def lead (T:TensorBlocks.Table):=52*header T+5000000
theorem invoice (legal:u.Legal) (re:Reach T sc u (after c)):
    charge T c≤lead T*(u.n*u.n):=by
  have y:=sizeRoom T legal
  have n:1≤u.n:=by have:=legal.2.1;have:=legal.1;omega
  have s:u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_left u.n n
  have q:header T≤header T*(u.n*u.n):=by
    simpa using Nat.mul_le_mul_left (header T) (Nat.le_trans n s)
  have h:=Nat.mul_le_mul_right (physical u.n) (four legal re)
  unfold charge activeFee emitFee tariff lead
  unfold directory physical at y
  unfold physical at h ⊢
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm (totalT c) 64,Nat.mul_left_comm u.n 64] at h ⊢
  omega

#print axioms invoice
#print axioms extent

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
