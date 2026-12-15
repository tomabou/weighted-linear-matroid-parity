import WordGaugeBitmapPocket
import WordGaugeBitmapDoor
import WordGaugeBitmapReturn
import WordFieldContactResidentJoin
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



theorem paidLink (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (base right back : List Code)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (pre : Pocket a.tab c X H name L₀ R w (WordRenewRoom.cap u W))
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (done : _root_.WordRAM.FieldCPU.ContactSeed.CardWords.Formed a.tab u (src c) X)
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (start : Start (ramp a d base right back) u (jump X base.length) n₀)
    (size : (ramp a d base right back).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (ramp a d base right back)
      (state C H (jump X base.length)) (.step (state C Y (jump y (base.length+3)))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤1+176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (ramp a d base right back) u (jump y (base.length+3))
        (max (stepIn base right).length (max (stair a.tab (stepIn base right) right).length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let left:=stepIn base right
  let prog:=ramp a d base right back
  have num:n₀≤n:=by have e:=expand 0 (by simp);omega
  have pos:=(rampStart a d base right back).1
  have pc:(stair a.tab left right).length+177≤n₀:=pos.trans size
  have p:base.length≤n₀:=by
    rw [rampLength] at pos
    exact Nat.le_trans (by omega) size
  have jumpRun:=entryJump (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (H:=H) (X:=X)
    a d base right back (fit.down (p.trans num))
  have newStart:Start prog u (jump X ((stair a.tab left right).length+177)) n₀:=
    ⟨⟨pc,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  have resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c):=by
    intro z U W j arr build keep
    exact _root_.WordRAM.FieldCPU.ContactSeed.CardWords.physicalInstalledRetained en.legal done arr build keep
  obtain ⟨y,Y,S',j,t,m₀,tr,used,bill,buf,wired,agree,fresh,hist,bound,st⟩:=
    historyRetain (d:=d) a C H weights left right back en busy input priceRoom pre.charged pre.panel
      pre.hints pre.route live pre.flags pre.countAt pre.archive.2 done.blanks resolve n₀ n
      coefficient exponent R₁ ww newStart size expand fit budget room space sp cost rect
  have out:left.length+2=base.length+3:=by unfold left;rw [stepLength]
  rw [out] at tr st
  change Run _ _ prog _ _ _ at tr jumpRun
  exact ⟨y,Y,S',j,_,m₀,jumpRun.append tr,used,by omega,buf,wired,agree,fresh,hist,bound,st⟩

#print axioms paidLink
end WordRAM.FieldCPU.ContactSeed.Returning
