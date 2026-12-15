import WordFieldReturnContact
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

theorem cut (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front back:List Code) (exitPC:Nat):
    ∃tail,repairImage a d front back exitPC=front++tail:=by
  obtain ⟨ys,eq⟩:=repairSuffix a d front back exitPC
  rw [eq]
  simp only [afterRepair,Flag.Fresh.afterPatch,Flag.Fresh.afterWrite,afterInstall,installImage,
     ChartNative.code,afterCopies,afterPeel,bitmapImage,ContactPeel.image,afterBitmap,link,List.append_assoc]
  exact ⟨_,rfl⟩

def reloadN (T:TensorBlocks.Table):Code:=.ordinary (.mov (.reg 19) (.reg (header T)))
def frame (T:TensorBlocks.Table) (base ret:Nat):List Code:=
  [reloadN T]++Reentry.restart++Rise.returnCode (base+12)++
  [.ordinary (.jump ret),.execute true Reentry.park]

theorem length (T:TensorBlocks.Table) (base ret:Nat):(frame T base ret).length=178:=by
  rw [frame,List.length_append,List.length_append,List.length_append,Rise.returnLength];rfl

def built (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front back:List Code) (ret:Nat):=
  repairImage a d (front++frame a.tab front.length ret) back front.length

theorem frontAt (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front back:List Code) (ret:Nat):
    ∃tail,built a d front back ret=front++frame a.tab front.length ret++tail:=
   cut .. 

/-- High and low interpretations of the returned state, including the raw labels. -/
structure Fresh (sc:Scalars P) (u:Input F P) (c:Cursor sc u) (D:File b) (R w K:Nat) : Prop where
  openAt : Reentry.ReadyFile D (Rise.beginAt c)
  paid : ∃V M buf, LowBank sc (grand u) (after c).book buf ∧
    TripleTable D V M (Rise.beginAt c) R w K ∧
    Ledger D sc u (after c) V M (desc w (grand u)) (Rise.beginAt c) [] ∧
    Fixed sc u (after c) (after c) buf V M (desc w (grand u)) (Rise.beginAt c) (Rise.baseOf c) D.main ∧
    Focused sc u (after c) V M (desc w (grand u)) (Rise.beginAt c) (Reentry.origin c)
  ptr : get D.main .gram 13 0 1=Reentry.origin c
  archive : Archived D.main (after c) (Rise.baseOf c) (physical u.n+1)
  metadata : Return.Output D.main (physical u.n) c

theorem parked {prog:List Code} (s:Charged c H H L₀ R w K) (sp:Small b p)
    (op:prog.getD p (.ordinary .abort)=.execute true Reentry.park) :
    ∃B, Run C I prog (state C H (jump X p)) (.step (state C B (jump X (p+1)))) 176 ∧
      Charged c B B L₀ R w K ∧ Reentry.Saved B.aux R w (Reentry.size c) ∧ B.main=H.main:=by
  obtain ⟨B,v,t,sw,eq,_⟩:=Reentry.parkSlot (C:=C) (I:=I) (σ:=lower b C X) s sp op
  exact ⟨B,v,⟨t.prices,t.index,t.prev,t.labels,t.turns,t.roster,fun _ _ _ _=>rfl,
    t.reg,t.dir,t.raw,t.address,t.source,t.align,t.slots⟩,sw,eq⟩

theorem recovered {prog:List Code} (s:Stowed T X c (Alumni.room T u) (Alumni.block T u))
    (live:Live T u S X) (pre:Start prog u (jump X p) n)
    (fit:Small b n) (atN:Small b (header T)) (op:prog.getD p (.ordinary .abort)=reloadN T):
    let Y:=swap19 X (physical u.n)
    Tick C I prog (state C H (jump X p)) (.step (state C H (jump Y (p+1)))) 1 ∧
    Live T u S Y ∧ Stowed T Y c (Alumni.room T u) (Alumni.block T u) ∧
    Start prog u (jump Y p) n ∧ Probe.index (lower b C Y) 19=physical u.n:=by
  have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have eq:=DonorScan.stateIndex (x:=X) C atN (fit.down (pre.moves.2 (header T)))
  have op':=WordBootScanInit.movAt (C:=C) (I:=I) (H:=H) (r:=19) (a:=header T)
    (fit.down pre.moves.1) op (eq.trans live.live.dim)
  have sz:Small b (physical u.n):=live.live.dim ▸ fit.down (pre.moves.2 (header T))
  rw [←raised C X _ (atN.down (by omega))] at op'
  have v:=held s live pre
  refine ⟨op',v.1,v.2.1,v.2.2,?_⟩
  rw [raised C X _ (atN.down (by omega))]
  exact write_read _ _ sz

#print axioms recovered
#print axioms parked

end WordRAM.FieldCPU.ContactSeed.Returning

