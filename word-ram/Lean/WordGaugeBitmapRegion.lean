import WordGaugeBitmapSurvive
import WordFieldContactRegion
import WordFieldContactInstall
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

def afterInstall (a:Recipe .rect (2*l) (4*l+1)) (front:List Code) :=
  installImage a front [] ((afterCopies a.tab front).length+(PortTwin.cmd a).size+1)

theorem afterInstallLen (a:Recipe .rect (2*l) (4*l+1)) (front:List Code) :
    (afterInstall a front).length=(afterCopies a.tab front).length+(PortTwin.cmd a).size+1:=by
  simp [afterInstall,installImage,ChartNative.code,ChartNative.body,PortChart.Cmd.length,Nat.add_assoc]

def afterRepair (a:Recipe .rect (2*l) (4*l+1)) (front:List Code):=
   Flag.Fresh.afterPatch a.tab true (afterInstall a front)
theorem beforeRepair (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code):
    ∃tail,afterRepair a front++back=installImage a front tail (afterInstall a front).length :=by
  let v := Flag.Recover.code a.tab true (afterInstall a front).length
  refine ⟨v++(Flag.guardCode a.tab++(Flag.Fresh.second a.tab ((afterInstall a front++v).length+6)++back)),?_⟩
  conv => rhs; arg 4; rw [afterInstallLen]
  simp only [afterRepair,Flag.Fresh.afterPatch,Flag.Fresh.afterWrite,v,afterInstall,
     installImage,ChartNative.code,List.append_assoc,List.cons_append,List.nil_append]

theorem indexRoom (t:TensorBlocks.Table) (legal:u.Legal):
    Seal.slot (directory t u.n) (physical u.n)+1<(region t u h).J ∧
    Flag.limit t u≤(region t u h).J ∧
    (∀i,PortGauge.Reroll.control t u.n≤i → 36<i ∧ i≠16 ∧ i≠Flag.register t u ∧ Flag.limit t u≤i):=by
  have p:=Flag.sizeRoom t legal
  have a:=legal.1
  have b₀:=legal.2.1
  unfold region
  dsimp only
  unfold Seal.slot PortGauge.Reroll.control PortGauge.Deck.key Flag.register
  unfold directory physical at *
  refine ⟨by omega,by omega,fun i hi=>by omega⟩
#print axioms indexRoom

end WordRAM.FieldCPU.ContactSeed

