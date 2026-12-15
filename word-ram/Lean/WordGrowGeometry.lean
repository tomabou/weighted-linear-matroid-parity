import WordGaugeDirectPlan
import WordGrowLanding
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.ContactSeed WordRAM.FieldCPU.ContactSeed.Returning
open Low32.Chrono.Tint Consult.Track
open RollKernel (Recipe)
open Consult.Track.Flow.Fuse.Stage.Warm
open Portal.Track (fullProgram writers headPC stationed program anchor)
set_option maxHeartbeats 900000
set_option maxRecDepth 8200
variable {a₀ a₁ t₀ t₁:List Code} {k:Nat}

theorem baseLen (t:TensorBlocks.Table) (h:a₀.length=a₁.length):
    (sendBase t a₀).length=(sendBase t a₁).length:=by
  simp only [sendBase,CardWords.deckFrontLen,CardWords.loopAfter,CardWords.headPC,
    CardWords.fieldsLen,CardWords.stubLen,CardWords.beforeDeckLen,Alumni.Flag.Layout.landedLen,
    sendAt,rebaseLength,rebaseEnd,afterMap,List.length_append,mapLen,signedLen,setupExit,canonFront,
    Alumni.Flag.afterLength,Gift.Restore.exit,Gift.exitLen,Gift.spendLen,Gift.endPC,Gift.landing,
    Gift.arm,Pull.beforeLen,Gift.dest,Debt.visitLen,Gift.lead,Gift.entrance,Gift.leadLowLen,
    Gift.leadRankLen,Gift.Restore.beforeLen,h]

theorem archLen (a:Recipe .rect (2*k) (4*k+1)) (halt stop:Nat) (h:a₀.length=a₁.length):
    (Alumni.image a a₀ [] halt).length=(Alumni.image a a₁ [] stop).length:=by
  simp only [Alumni.image,DonorScan.archiveImage,DonorScan.stampedImage,
    ChartNative.code,List.length_append,List.length_cons,List.length_nil,ChartNative.body,
    DonorScan.stampedLength,DonorScan.pivotStart,DonorScan.candidate,
    DonorScan.decideAt,DonorScan.deck,DonorScan.entry,Alumni.longLength]
  rw [h]

theorem rampLen (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (right:List Code) (h:a₀.length=a₁.length):
    (ramp a d a₀ right []).length=(ramp a d a₁ right []).length:=by
  unfold ramp historical built repairImage ContactPeel.installedImage
  apply archLen
  simp only [Alumni.contactHead,Alumni.launchLength,DonorScan.normalizeLen,ContactPeel.renewedInputLen,
    ContactPeel.renewedLen,ContactPeel.exitPC,ContactPeel.rackEntryLength,ContactPeel.rackEntry,
    ContactPeel.peelLength,ContactPeel.pivotAt,ContactPeel.bitmapLength,DonorScan.rackInput,
    List.length_append,afterRepair,Alumni.Flag.Fresh.patchLen,afterInstallLen,copiedLength,
    copiedAt,Returning.length,stair,stepLength,h]

theorem rampAppend (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (base right back:List Code):
    ramp a d base right []++back=ramp a d base right back:=by
  unfold ramp historical built repairImage ContactPeel.installedImage Alumni.image
    DonorScan.archiveImage DonorScan.stampedImage ChartNative.code
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem subLen (a:Recipe .rect (2*k) (4*k+1)) (e:Joined.Exits) (out:Nat)
    (h:a₀.length=a₁.length):
    (fullProgram a a₀ e out []).length=(fullProgram a a₁ e out []).length:=by
  simp only [fullProgram,writers,headPC,stationed,program,executable,library,anchor,List.length_append,h]

theorem warmLen (a:Recipe .rect (2*k) (4*k+1)) (e:Joined.Exits) (out:Nat)
    (h:a₀.length=a₁.length) (t:t₀.length=t₁.length):
    (programAt a a₀ t₀ [] e out).length=(programAt a a₁ t₁ [] e out).length:=by
  unfold programAt
  rw [h]
  apply subLen
  simp only [splice,List.length_append,lineSize,h,t]

theorem clockLen (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through:List Code):
    (assembledClock a d ex resume halt alt q dest rise seedPc init middle through []).length=
    (assembledClock a d ex resume halt alt 0 dest 0 seedPc init middle through []).length:=by
  rw [(onClock a d ex resume halt alt q dest rise seedPc init middle through []).1,
    (onClock a d ex resume halt alt 0 dest 0 seedPc init middle through []).1]
  apply rampLen
  apply baseLen
  rw [crossedLen,crossedLen,List.length_append,List.length_append,blockLen,blockLen]

theorem clockAppend (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code):
    assembledClock a d ex resume halt alt q dest rise seedPc init middle through []++back=
    assembledClock a d ex resume halt alt q dest rise seedPc init middle through back:=by
  rw [(onClock a d ex resume halt alt q dest rise seedPc init middle through []).1,
    (onClock a d ex resume halt alt q dest rise seedPc init middle through back).1]
  exact rampAppend ..
#print axioms clockLen
#print axioms clockAppend
end WordAudit.Clock.Agenda.Send.High.Grid
