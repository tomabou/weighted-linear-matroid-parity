import WordFieldReturnAfter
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


theorem dispatch (front tail:List Code) (dest:Nat) (pc:Small b (front.length+177))
    (en:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (room:Seeds.Room b w K R (2000*grand u+10) price)
    (s:Charged c H H L₀ R w K)
    (saved:Reentry.Saved H.aux R w (Reentry.size c))
    (kept:Reentry.Frame H Z)
    (chart:Reentry.Chart (after c) Z.main (physical u.n+1))
    (record:Low32.Chrono.Record.Data Z.main (physical u.n) (after c))
    (st:Stowed T X c (Alumni.room T u) (Alumni.block T u)) (live:Live T u S X)
    (pre:Start (front++frame T front.length dest++tail) u (jump X front.length) n)
    (fit:Small b n) (atN:Small b (header T)):
    let Y:=swap19 X (physical u.n)
    ∃D q, Run C I (front++frame T front.length dest++tail) 
       (state C Z (jump X front.length)) (.step (state C D (jump Y dest))) q ∧ 
       q≤348+Rise.returnCost c R w price ∧ Fresh sc u c D R w K ∧
       Live T u S Y ∧ Stowed T Y c (Alumni.room T u) (Alumni.block T u) ∧
       Start (front++frame T front.length dest++tail) u (jump Y dest) (max dest n):=by
  let Y:=swap19 X (physical u.n)
  have op: (front++frame T front.length dest++tail).getD front.length (.ordinary .abort)=reloadN T:=by
    exact WordBootCell.embedded front (frame T front.length dest) tail 0 (by rw [length]; decide)
  obtain ⟨first,lv,stow,go,reg⟩:= recovered (C:=C) (I:=I) (H:=Z) st live pre fit atN op
  let hd:=front++[reloadN T]
  have l:hd.length=front.length+1:=by unfold hd;rw [List.length_append];rfl
  obtain ⟨D,q,run,fee,fresh⟩:=afterContact (C:=C) (I:=I) (σ:=lower b C Y) hd
    ([.execute true Reentry.park]++tail) dest (pc.down (by rw [l];omega)) en busy input big reg room s saved kept chart record
  rw [l] at run
  refine ⟨D,1+q,?_,by omega,fresh,lv,stow,?_⟩
  · simp only [hd,follow,frame,List.append_assoc,List.cons_append,List.nil_append] at run first ⊢
    exact (Run.one first).append run
  · have wide:=raiseStart go (Nat.le_max_right dest n)
    exact ⟨⟨Nat.le_max_left _ _,wide.moves.2⟩,wide.prog,wide.rows,wide.pairs,wide.columns⟩

theorem parkAt (T:TensorBlocks.Table) (front tail:List Code) (dest:Nat):
    (front++frame T front.length dest++tail).getD (front.length+177) (.ordinary .abort)=.execute true Reentry.park:=by
  let seg:=front++[reloadN T]++Reentry.restart++Rise.returnCode (front.length+12)
  have n:seg.length=front.length+176:=by
    unfold seg;rw [List.length_append,List.length_append,List.length_append,Rise.returnLength];rfl
  have h:=WordBootCell.embedded seg [.ordinary (.jump dest),.execute true Reentry.park] tail 1 (by simp)
  rw [n] at h
  simp only [seg,frame,List.append_assoc] at h ⊢
  exact h

#print axioms dispatch
#print axioms parkAt

end WordRAM.FieldCPU.ContactSeed.Returning

