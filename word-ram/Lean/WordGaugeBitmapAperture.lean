import WordGaugeBitmapInstalled
import WordFieldContactInstalled
import PortChartGaugeTrimMove
import PortCopyShows
namespace WordRAM.FieldCPU.ContactSeed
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
variable {T:TensorBlocks.Table}
theorem aperture (legal:u.Legal)
    (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c)):
    (∀i∈(src c).board.X++(src c).board.Y,i<physical u.n) ∧
    5*(src c).board.X.length+1≤2*physical u.n ∧
    5*((src c).board.X++(src c).board.C).length+1≤2*physical u.n:=by
  have a:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  obtain ⟨ready,_,_,_,_,act⟩:=re.authorized
  have full:(src c).front.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
  have x:(src c).board.X.length≤(src c).front.desk.shelf.axes.length:=
    ParityDefect.subset_bound (List.nodup_append.mp a.exact.2.2.2.1).1
      (fun _ m=>a.onShelf (List.mem_append_left _ m))
  have y:=four legal next
  change 4*(PortController.span u+2*((src c).board.old++(src c).board.new).reverse.length)≤_ at y
  rw [List.length_reverse,List.length_append] at y
  have z:(src c).board.C.length=(src c).board.new.length:=by
    simp [ForestLine.Executable.Proposal.C,ForestLine.Executable.Proposal.newGates,ParityConnect.reserved]
  rw [List.length_append,z]
  obtain ⟨g,d,_⟩:=WordAudit.sizes legal
  exact ⟨fun _ hi=>(WordOrbit.Packed.high legal re).2 _ (a.onShelf hi),by omega,by omega⟩

theorem freshRange {mid:Ctrl F P} (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (arr:Arrival T u S A J X mid (src c)):
    ∀i∈(src c).board.src++((src c).board.beforeCols++(src c).board.T),i<physical u.n:=
  PortCopyRoster.room (fun i hi=>(WordOrbit.Packed.high legal re).2 i
    (((PortTwin.axes (src c)).1.append (PortTwin.axes (src c)).2).mem_iff.mpr hi))
      (PortCopyRoster.project arr.site.deck)

theorem restore {dst y : Ctrl F P} {reg:PortGauge.Trim.Region}
    (res:PortGauge.Trim.Resident T u h.board reg dst)
    (above:∀i,PortGauge.Reroll.control T u.n≤i→y.index i=dst.index i)
    (height:y.index (header T+1)=dst.index (header T+1))
    (price:y.value=dst.value):
    PortGauge.Trim.Resident T u h.board reg y:=
  res.move (fun i m _ _=>above i m) (by rw [height];exact res.room) (res.due.move price)

open DonorScan (rackInput)
def repairImage (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front back:List Code) (halt:Nat):=
  ContactPeel.installedImage a d (afterRepair a front) back halt
theorem repairSuffix (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front back:List Code) (halt:Nat):
    ∃suffix,repairImage a d front back halt=afterRepair a front++suffix:=by
  obtain ⟨v,x⟩:=ContactPeel.installedPivot a d (afterRepair a front) back halt
  obtain ⟨q,z⟩:=ContactPeel.firstPrefix a (rackInput (afterRepair a front)) v
    (ContactPeel.renewedRack a (afterRepair a front)).length
  rw [repairImage,x,z,rackInput,List.append_assoc]
  exact ⟨_,rfl⟩

#print axioms aperture
#print axioms freshRange
#print axioms restore

end WordRAM.FieldCPU.ContactSeed

