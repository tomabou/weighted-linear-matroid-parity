import WordFieldReturnCanonical
import WordGaugeBitmapTransition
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

open WordAudit (blockCount blockWidth blockDims)

open ContactPeel (installedNumericFee)
open Rise (priceAt phaseUnit returnCost)

theorem bridge (legal:u.Legal) :
    phaseUnit u≤12*(u.n*u.n*width u.n) ∧ physical u.n≤256*(u.n*u.n*width u.n) ∧
      1≤u.n*u.n*width u.n:=by
  obtain ⟨pos,_,sz⟩:=WordAudit.sizes legal
  have pn:0<u.n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have hn:grand u≤2*u.n:=by have a:=legal.2.1;unfold grand ParityPriceDigits.count Input.n at *;omega
  have wp:=FiveBound.width_pos pn
  have c:=FiveBound.width_cover u.n
  rw [Nat.pow_two] at c
  have w:blockWidth (grand u)≤3*width u.n:=by
    have e:=(blockDims pos).2.2.2
    apply Nat.le_of_not_gt;intro bad
    have z:=Nat.mul_le_mul (Nat.le_of_lt bad) (Nat.le_of_lt bad)
    rw [show 3*width u.n*(3*width u.n)=9*(width u.n*width u.n) by ring] at z
    omega
  have n₁:u.n≤u.n*u.n*width u.n:=(Nat.le_mul_of_pos_right _ pn).trans (Nat.le_mul_of_pos_right _ wp)
  refine ⟨?_,by omega,by omega⟩
  have k:=Nat.mul_le_mul hn (Nat.mul_le_mul hn w)
  rw [show 2*u.n*(2*u.n*(3*width u.n))=12*(u.n*u.n*width u.n) by ring] at k
  exact k

theorem combined {a:Recipe .rect (2*l) (4*l+1)} {j j₀ R₁:Nat}
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (d coeff power:Nat)
    (newFee:j₀*width u.n≤freshLimit c)
    (rackFee:j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length))
    (rect:StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)):
    Signals.cap c+Flag.charge a.tab c+(rebaseFee a.tab u.n+11)+
      (176+(repairBase a c j₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+
        installedNumericFee a c R₁ j+contactFee a.tab c d coeff power R₁))+348+
         returnCost c (blockCount (grand u)) (blockWidth (grand u)) (priceAt u)+
         (43+(physical u.n-(after c).book.cs.length)*87))
      ≤(_root_.WordRAM.FieldCPU.ContactSeed.Invoice.totalRate a.tab d R₁ coeff power u.n+2520023000)*(u.n*u.n*width u.n):=by
  have e:=en.reenter busy
  have a₀:=_root_.WordRAM.FieldCPU.ContactSeed.Invoice.transition en.legal en.reached e.reached d coeff power newFee rackFee rect
  have a₁:=Rise.returnTariff e
  obtain ⟨a₂,a₃,a₄⟩:=bridge en.legal
  rw [Nat.add_mul]
  omega

#print axioms bridge
#print axioms combined

end WordRAM.FieldCPU.ContactSeed.Returning

