import WordFieldReturnCycle
namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}


/-- Jump past the two-word History initializer, the caller's continuation,
and the 177-word return-to-dispatch routine. -/
def hurdle (base right:List Code):List Code:=
  [.ordinary (.jump (base.length+180+right.length))]
def stepIn (base right:List Code):=base++hurdle base right
def ramp (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (base right back:List Code):=
  historical a d (stepIn base right) right back
theorem stepLength (base right:List Code):(stepIn base right).length=base.length+1:=by
  rw [stepIn,List.length_append];rfl
theorem rampLength (T:TensorBlocks.Table) (base right:List Code):
    (stair T (stepIn base right) right).length+177=base.length+180+right.length:=by
  rw [stair,List.length_append,List.length_append,stepLength]
  have e:(Return.Inactive.program T).length=2:=rfl
  omega
theorem rampStart (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (base right back:List Code):
    (stair a.tab (stepIn base right) right).length+177≤(ramp a d base right back).length ∧
    ∃tail,ramp a d base right back=base++hurdle base right++tail:=by
  obtain ⟨tail,eq⟩:=frontAt a d (stair a.tab (stepIn base right) right) back (stepIn base right).length
  unfold ramp historical
  rw [eq]
  constructor
  · rw [List.length_append,List.length_append,Returning.length];omega
  refine ⟨Return.Inactive.program a.tab++right++frame a.tab
    (stair a.tab (stepIn base right) right).length (stepIn base right).length++tail,?_⟩
  simp only [stepIn,stair,List.append_assoc]

theorem entryJump (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (base right back:List Code)
    (room:Small b base.length):
    Run C I (ramp a d base right back) (state C H (jump X base.length))
      (.step (state C H (jump X ((stair a.tab (stepIn base right) right).length+177)))) 1:=by
  obtain ⟨tail,eq⟩:=(rampStart a d base right back).2
  rw [rampLength,eq]
  have q:=(WordBootCell.embedded base (hurdle base right) tail 0 (by exact Nat.zero_lt_succ 0))
  exact Run.one (WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=lower b C X) (H:=H)
    (pc:=base.length) (dest:=base.length+180+right.length) room q)

#print axioms entryJump
end WordRAM.FieldCPU.ContactSeed.Returning
