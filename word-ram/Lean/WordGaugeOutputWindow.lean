import WordGaugeOutputNumeric
import WordGaugeBitmapDoor
namespace WordRAM.Native.Flow

open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordRAM.Native.Low32.Chrono.Tint
open Numeric
set_option maxRecDepth 12300
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {l p n d h:Nat} {xs ys zs back:List Code}

theorem byScan (v:xs.all (fun i => !(prints i))=true) : Dry xs:=by
  intro i mi
  simpa using List.all_eq_true.mp v i mi

/-- A segment can be extended by a print-free block after an arbitrary prefix
(including other terminal emitters). -/
def Ext (xs ys:List Code):Prop:=∃mid,ys=xs++mid ∧ Dry mid
theorem Ext.refl (xs:List Code) : Ext xs xs:=⟨[],(List.append_nil _).symm,nilDry⟩
theorem Ext.extend (e:Ext xs ys) (s:Dry zs):Ext xs (ys++zs):=by
  obtain ⟨m,rfl,a⟩:=e
  exact ⟨m++zs,List.append_assoc ..,a.cat s⟩
theorem Ext.trans (e:Ext xs ys) (f:Ext ys zs):Ext xs zs:=by
  obtain ⟨_,rfl,k⟩:=f
  exact e.extend k

theorem Ext.piece {b:Nat} {S:Nat→Prop} (e:Ext xs ys) (a:Piece b p xs S):Piece b p ys S:=by
  obtain ⟨m,rfl,v⟩:=e
  simpa using a.cat (v.piece _ _)

theorem Ext.code {c:PortChart.Cmd} (e:Ext xs ys) (a:DryCmd c) (ret:Nat) (z:Dry zs):
    Ext xs (ChartNative.code c ys ret zs):=
  (e.extend (a.body _)).extend (Dry.cons_iff.mpr ⟨rfl,z⟩)

theorem Ext.link (e:Ext xs ys) (t:TensorBlocks.Table):Ext xs (ContactPeel.afterPeel t ys):=by
  have bmp:Ext xs (ContactPeel.afterBitmap t ys):=
    (e.extend (Dry.place _ _ _)).extend nilDry
  exact ((bmp.extend (Dry.peel _ _)).extend (byScan rfl)).extend nilDry

theorem Ext.install (e:Ext xs ys) (a:Recipe .rect (2*l) (4*l+1)):
    Ext xs (ContactSeed.afterInstall a ys):=
  ((e.link a.tab).code (seedDry _) _ nilDry).code (twinDry a) _ nilDry

theorem Ext.repair (e:Ext xs ys) (a:Recipe .rect (2*l) (4*l+1)):
    Ext xs (ContactSeed.afterRepair a ys):=by
  unfold ContactSeed.afterRepair Alumni.Flag.Fresh.afterPatch Alumni.Flag.Fresh.afterWrite
  refine Ext.extend (Ext.extend (Ext.extend (e.install a) ?_) ?_) ?_ <;> exact byScan rfl

theorem Ext.rack (e:Ext xs ys) (a:Recipe .rect (2*l) (4*l+1)):
    Ext xs (ContactPeel.renewedInput a ys):=by
  have parked:Ext xs (DonorScan.rackInput ys):=e.extend (byScan rfl)
  have before:Ext xs (ContactPeel.beforeRack a (DonorScan.rackInput ys)):=
    (parked.link _).code (applyDry a) _ nilDry
  have cmd:DryCmd (ContactPolish.rawRackCommand a):=
    .seq (.seq (mapsDry _) (indexDry _)) (polishDry a)
  unfold ContactPeel.renewedInput
  exact (show Ext xs (ContactPeel.renewedRack a ys) from before.code cmd _ nilDry).extend (byScan rfl)

theorem Ext.head (e:Ext xs ys) (T:TensorBlocks.Table) (d:Nat):
    Ext xs (Alumni.contactHead T ys d):=by
  unfold Alumni.contactHead Alumni.launchDeck DonorScan.afterNormalize
  refine Ext.extend (Ext.extend e ?_) ?_ <;> exact byScan rfl

theorem Ext.stamped (e:Ext xs ys) (t:TensorBlocks.Table) (stop:Nat):
    Ext xs (DonorScan.stampedFront t ys stop):=by
  unfold DonorScan.stampedFront DonorScan.pivotPrefix
  have deck:Ext xs (DonorScan.deck ys stop):=e.extend (byScan rfl)
  have late:Ext xs (DonorScan.loopCode t ys (DonorScan.pivotStart t ys stop) stop []):=by
    unfold DonorScan.loopCode
    refine deck.code (donorDry _) _ ?_
    exact byScan rfl
  exact late.extend (byScan rfl)

theorem Ext.arch (e:Ext xs ys) (a:Recipe .rect (2*l) (4*l+1)) (halt:Nat):
    ∃mid,Alumni.image a ys back halt=xs++mid++back ∧ Dry mid:=by
  let front:=Alumni.prelude ys halt
  have ext:Ext xs front:=e.extend (byScan rfl)
  have car:Ext xs (DonorScan.archiveFront front ys.length):=by
    unfold DonorScan.archiveFront
    refine Ext.extend (Ext.extend ext ?_) ?_ <;> exact byScan rfl
  have part:=car.stamped a.tab (DonorScan.failAt front)
  let args:List Code:=[.execute false Archive.archiveCmd,.ordinary (.jump ys.length)]
  let q:=DonorScan.renewPC a front ys.length
  have w:=part.code (cmdDry a) q (show Dry args from byScan rfl)
  obtain ⟨mid,eq,ok⟩:=w
  refine ⟨mid,?_,ok⟩
  rw [←eq]
  simp only [Alumni.image,DonorScan.archiveImage,DonorScan.stampedImage,ChartNative.code,
    front,args,q,List.append_assoc,List.cons_append,List.nil_append]


open WordRAM.FieldCPU.ContactSeed.Returning
theorem rampDry (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (base right back:List Code):
    ∃head tail,ContactSeed.Returning.ramp a d base right back=base++head++right++tail++back ∧
        Dry head ∧ Dry tail:=by
  let q:=stair a.tab (stepIn base right) right
  have f:Ext q (q++ContactSeed.Returning.frame a.tab q.length (stepIn base right).length):=
    (Ext.refl _).extend (byScan rfl)
  obtain ⟨m,eq,dry⟩:=(((f.repair a).rack a).head a.tab d).arch (back:=back) a q.length
  refine ⟨hurdle base right++Return.Inactive.program a.tab,m,?_,byScan rfl,dry⟩
  unfold ContactSeed.Returning.ramp historical built ContactSeed.repairImage ContactPeel.installedImage
  rw [eq]
  simp only [q,stair,stepIn,List.append_assoc]

#print axioms rampDry
end WordRAM.Native.Flow
