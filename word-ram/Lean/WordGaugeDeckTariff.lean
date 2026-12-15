import WordGaugeDeckReady

namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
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

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

theorem tariff (legal:u.Legal) (next:Reach T sc u (after c)) (hj:j≤totalC c) :
    readyFee T c≤5000*(physical u.n*physical u.n)+26*header T ∧
    loaderFee c (block T u) j≤5000*physical u.n+52*header T:=by
  let N:=physical u.n
  let r:=totalT c
  let k:=totalC c
  have l:r≤N:=fits legal next
  have span0:span u+2*k=r:=rfl
  have p:1≤N:=by obtain ⟨a,b,_⟩:=WordAudit.sizes legal;unfold N;omega
  have g:k≤N:=by omega
  have e₁:=Nat.mul_le_mul g (show 7+117*r≤7+117*N by omega)
  have e₂:=Nat.mul_le_mul_left (55+3*(110+13*N)) l
  have scale:N≤N*N:=Nat.le_mul_of_pos_left _ p
  have h:directory T u.n=header T+8+3*N:=rfl
  change 54+(5+k*(7+117*r))+9+(13+94*N+30*r)+
      (5+k*140+(20+82*span u+743*k)+(4+N*82+(4+r*157)+1))+155+
      (51+13*(directory T u.n+40*N+(directory T u.n+32*N)+r)+(55+3*(110+13*N))*r) ≤
      5000*(N*N)+26*header T ∧
    98+(50+26*(directory T u.n+40*N)+440*N+250+13*(N+(r+j)+2*(directory T u.n+40*N))) ≤
       5000*N+52*header T
  change j≤k at hj
  rw [Nat.mul_add N 7, Nat.mul_left_comm N 117] at e₁
  rw [Nat.add_mul _ _ N, Nat.mul_assoc 3 _ N, Nat.add_mul 110 _ N, Nat.mul_assoc 13 N N] at e₂
  omega
#print axioms tariff
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
