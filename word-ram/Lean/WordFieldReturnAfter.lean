import WordFieldReturnLayout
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


def follow (base ret:Nat):List Code:=
  Reentry.restart++Rise.returnCode (base+11)++[.ordinary (.jump ret)]

theorem afterContact (front tail:List Code) (dest:Nat) (pc:Small b (front.length+175))
    (en:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Seeds.Room b w K R (2000*grand u+10) price)
    (s:Charged c H H L₀ R w K)
    (parked:Reentry.Saved H.aux R w (Reentry.size c))
    (kept:Reentry.Frame H Z)
    (chart:Reentry.Chart (after c) Z.main (physical u.n+1))
    (record:Low32.Chrono.Record.Data Z.main (physical u.n) (after c)):
    ∃D q,Run C I (front++follow front.length dest++tail) (atPC σ Z front.length)
      (.step (atPC σ D dest)) q ∧ q≤347+Rise.returnCost c R w price ∧ Fresh sc u c D R w K:=by
  let code:=Rise.returnCode (front.length+11)
  obtain ⟨B,V,M,start,rst,gr,_,_,_⟩:=Reentry.resumeAt (C:=C) (I:=I) (σ:=σ) front
    (code++[.ordinary (.jump dest)]++tail) (pc.down (by omega)) s parked kept
  have copy:Reentry.Chart (after c) B.main (physical u.n+1):=
    chart.copy (fun _ _ _ _ _=>by unfold get;rw [gr])
  have data:Low32.Chrono.Record.Data B.main (physical u.n) (after c):=by
    intro k mk i mi
    unfold Low32.Chrono.Record.Cell get
    rw [gr];exact record _ mk _ mi
  obtain ⟨buf,bank⟩:=lowWitness en.legal s room.cap
  let f:=front++Reentry.restart
  have l:f.length=front.length+11:=by unfold f;rw [List.length_append];rfl
  obtain ⟨D,q,V',M',run,fee,cfg,tab,log,_,arc,fixed,focus,pin,md,_⟩:=
    Rise.returnAt (C:=C) (I:=I) (σ:=σ) f ([.ordinary (.jump dest)]++tail)
      (pc.down (by rw [l];omega)) en busy input big nreg room rst copy data bank
  rw [l] at run
  let h:=f++code
  have m:h.length=front.length+175:=by unfold h code;rw [List.length_append,l,Rise.returnLength]
  have j:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dest:=dest)
     (pr:=h++[.ordinary (.jump dest)]++tail)
     (show Small b h.length from m.symm ▸ pc)
     (WordBootCell.embedded h [.ordinary (.jump dest)] tail 0 (by simp))
  rw [m] at j
  simp only [h,f,code,follow,List.append_assoc] at start run j ⊢
  exact ⟨D,_,start.append (run.append (.one j)),by omega,
    cfg,⟨V',M',buf,bank,tab,log,fixed,focus⟩,pin,arc,md⟩

#print axioms afterContact

end WordRAM.FieldCPU.ContactSeed.Returning

