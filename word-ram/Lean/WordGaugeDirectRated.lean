import WordGaugeResumeJump
import WordFieldContactLayoutDeck
namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest Contact)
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




open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (landed allowance)
variable {A₀ : File b} {S₀ : FiveStore.Store F}
/-- One fixed suffix: signed archive and copied card materialization, exact
old-pair peel/twin install, sparse price normalization, and live return.
The last word executed is an actual jump to the caller's common reentry. -/
theorem paidTailBound (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (weights : Ix b→Word b) (front back : List Code) (dest : Nat)
    (en : Enabled a.tab sc u (contactAt c).x) (busy : 0<(after c).debt u) (contact : (src c).Contact sc u)
    (input : WordSize.Axis.Integers sc u W)
    (priceRoom : Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (pre : Pocket a.tab c X H name L₀ R w (WordRenewRoom.cap u W))
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X) (high : HighAt a.tab u X)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (hist : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (n₀ endRoom coefficient exponent R₁ : Nat)
    (ww : W≤(u.n+2)^d)
    (deckBudget : Small b (n+2*allowance a.tab u.n+
      ((13+99*physical u.n)+3+Archive.count c*CardWords.fee (physical u.n))))
    (deckHigh : Small b (physical u.n+1))
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤endRoom)
    (fit : Small b endRoom)
    (budget : Small b (endRoom+boundConstant a.tab R₁*(u.n*u.n*width u.n)))
    (room : ∀j,j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    let base:=_root_.WordRAM.FieldCPU.ContactSeed.CardWords.deckFront a.tab (landed a.tab front)
    let code:=ramp a d base (resumeCode dest) back
    base.length≤n → code.length≤n₀ →
    (n+2*allowance a.tab u.n)+(20+99*physical u.n+Archive.count c*CardWords.fee (physical u.n))≤n₀ →
    Start code u (jump X front.length) n →
    ∃ (y : Ctrl F P) (Y : File b) (S' : FiveStore.Store F) (j r t m₀ k : Nat),
      Run C ⟨Ordinary.image b C u,weights⟩ code (state C H (jump X front.length))
        (.step (state C Y (jump y dest))) ((j+r)+t+1) ∧
      j≤2*allowance a.tab u.n ∧ r≤20+99*physical u.n+Archive.count c*CardWords.fee (physical u.n) ∧
      m₀*width u.n≤freshLimit c ∧
      t≤1+176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+
        installedNumericFee a c R₁ k+Alumni.contactFee a.tab c d coefficient exponent R₁))+
        348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      k*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start code u (jump y dest) (max dest (max code.length
          (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c
            (endRoom+installedNumericFee a c R₁ k)) 0))) := by
  intro base code pc size quota initial
  let right:=resumeCode dest
  obtain ⟨slotLen,tail,tailEq⟩:=rampStart a d base right back
  have codeEq : code=base++(hurdle base right++tail) := tailEq.trans (List.append_assoc ..)
  rw [codeEq] at initial
  obtain ⟨x,Z,j,r,run,cost₁,cost₂,atDeck,formed,pocket,now,_⟩:=
    _root_.WordRAM.FieldCPU.ContactSeed.CardWords.layoutDeck (C:=C) weights front (hurdle base right++tail) en.legal en.reached
      (en.reached.renew busy) contact pre live high old hist same copy pc deckBudget deckHigh initial
  change Run _ _ (base++(hurdle base right++tail)) _ _ _ at run
  change Start (base++(hurdle base right++tail)) u (jump x base.length) _ at atDeck
  rw [←codeEq] at run atDeck
  have stage : Start code u (jump x base.length) n₀ := raiseStart atDeck (by omega)
  obtain ⟨y,Y,S',k,t,m₀,paid,jb,bill,lv,stowed,matrix,fresh,history,kb,cursor⟩:=
    paidLink (d:=d) a C Z weights base right back en busy input priceRoom pocket now formed
      n₀ endRoom coefficient exponent R₁ ww stage size expand fit budget room space sp cost rect
  have jumpFits : Small b (base.length+3) := by
    have lower : base.length+180+right.length≤code.length :=
      (rampLength a.tab base right ▸ slotLen)
    have le : n₀≤endRoom := by have z:=expand 0 (by simp);omega
    exact fit.down (by omega)
  have go := resumeOnce (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (H:=Y) (X:=y)
    a d base back dest jumpFits
  refine ⟨y,Y,S',j,r,t,m₀,k,run.append (paid.append go),cost₁,cost₂,jb,bill,lv,
    stowed,matrix,fresh,history,kb,?_⟩
  let baseBound:=max (stepIn base right).length (max (stair a.tab (stepIn base right) right).length
    (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ k)) 0))
  let finalBound:=max dest baseBound
  have le : baseBound≤finalBound := le_max_right _ _
  have out : Start code u (jump y dest) finalBound :=
    ⟨⟨le_max_left _ _,fun i=>(cursor.moves.2 i).trans le⟩,
      cursor.prog.trans le,cursor.rows.trans le,cursor.pairs.trans le,cursor.columns.trans le⟩
  have low : (stair a.tab (stepIn base right) right).length+177≤code.length:=slotLen
  have eq:=rampLength a.tab base right
  apply raiseStart out
  unfold finalBound baseBound
  rw [stepLength]
  omega

#print axioms paidTailBound
end WordRAM.FieldCPU.ContactSeed.Returning

