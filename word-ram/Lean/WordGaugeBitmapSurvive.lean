import WordGaugeBitmapRepair
import PortSeedEntry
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

namespace Recover
variable {slot:Bool} {A J:Nat} {mid dst:Ctrl F P} {S':FiveStore.Store F}

theorem facts (T:TensorBlocks.Table) (slot:Bool) (legal:u.Legal):
    let i:=atCell T slot u
    PortChart.archive T u.n≤i ∧ (i<queueBase T u ∨ PortChart.positions T u≤i) ∧
      i≠PortGauge.Reroll.control T u.n+13 ∧ PortGauge.Deck.key T u.n+1≤i ∧
      (i<PortTwin.Seed.scratch T u ∨ PortTwin.Seed.scratch T u+physical u.n≤i) ∧
      i<directory T u.n+physical u.n*physical u.n:=by
  intro i
  have le:=legal.2.1
  have hm:=legal.1
  have n:64≤physical u.n:=by unfold physical;omega
  have l:=Nat.mul_le_mul_right (physical u.n) n
  have s:=sizeRoom T legal
  cases slot
  · change PortChart.archive T u.n≤atCell T false u ∧ _
    simp only [i,normal,PortGauge.Reroll.control,PortGauge.Deck.key,PortTwin.Seed.scratch,
      StencilPivotCursor.key,PortChart.positions,queueBase,PortChart.flags,PortChart.archive,directory,physical]
    unfold physical at l;omega
  simp only [i,sealed,Seal.slot,PortGauge.Reroll.control,PortGauge.Deck.key,PortTwin.Seed.scratch,
    PortChart.positions,queueBase,PortChart.flags,PortChart.archive,directory,physical]
  unfold limit queueBase PortChart.flags PortChart.archive directory physical at s
  unfold physical at l;omega

theorem installed (legal:u.Legal)
    (form:PortTwin.Seed.Form T u A J ctrl U.board.newGates)
    (a:PortTwin.Seed.Arrival T u S A J ctrl mid U)
    (b₁:PortTwin.Built T u S S' (PortTwin.Seed.scratch T u) A J mid dst U j)
    (arr:slot=true→Seal.slot (directory T u.n) (physical u.n)+1<J)
    (cell:ctrl.index (atCell T slot u)=nodes u):
    dst.index (atCell T slot u)=nodes u:=by
  obtain ⟨lo,off,ne,high,away,_⟩:=facts T slot legal
  have before:atCell T slot u<J:=by
    cases slot
    · have h:=form.start
      rw [normal];unfold PortGauge.Reroll.control PortGauge.Deck.key at h
      unfold StencilPivotCursor.key;omega
    rw [sealed];exact arr rfl
  have l:atCell T slot u<A:=Nat.lt_trans before (Nat.lt_of_le_of_lt (Nat.le_add_right ..) form.stop)
  exact (b₁.guard.keep _ high l away).trans ((a.preserve _ lo l off ne (.inl before)).trans cell)

theorem nextWidth
    (a:PortTwin.Seed.Arrival T u S A J ctrl mid U)
    (b₁:PortTwin.Built T u S S' (PortTwin.Seed.scratch T u) A J mid dst U j)
    (height:directory T u.n+physical u.n*physical u.n≤ctrl.index (header T+1)):
    directory T u.n+physical u.n*physical u.n≤dst.index (header T+1):=by
  exact Nat.le_trans (Nat.le_trans height a.frame.alloc) b₁.guard.alloc

theorem feeBound (legal:u.Legal) :
    fee T slot u≤(13*header T+65000)*u.n:=by
  have h:=legal.1
  have l:=legal.2.1
  have p:1≤u.n:=by omega
  have a:header T≤header T*u.n:=by simpa using Nat.mul_le_mul_left (header T) p
  unfold fee atCell stem grand ParityPriceDigits.count
  rw [Nat.add_mul,Nat.mul_assoc]
  cases slot <;>simp only [offset,ite_true,Bool.false_eq_true,ite_false,physical]
  all_goals unfold Input.n at *;omega
#print axioms installed
#print axioms feeBound
end Recover

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
