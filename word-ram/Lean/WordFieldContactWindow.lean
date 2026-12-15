import WordFieldContactPeel
import WordAuditScan

/-! Specialize the native support peel to a reached, genuine contact.
The dimension of its exchange list is charged by the real live state,
and all tie resolution is the deterministic numeric peel. -/
namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Sheet)
open PortChart.Exit (Harvest)
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open WordRelative.Source (Reach)
open WordRAM.Native.Low32.Chrono.Decode (Data)
open RollCode (Tape pack)
set_option maxRecDepth 9000
set_option maxHeartbeats 710000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {sh : Sheet F P}
  {b f n top ret : Nat} {ctrl : Ctrl F P} {X : Tape F}
  {S : FiveStore.Store F} {names : Nat→Nat} {t : TensorBlocks.Table} {ptr : Nat}

theorem hopWindow (legal : u.Legal) (re : Reach t sc u sh) (contact : sh.harvest.Contact sc u) :
    5*sh.harvest.board.X.length+1≤2*physical u.n := by
  obtain ⟨ready,_,_,_,_,act⟩:=re.authorized
  have full : sh.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
  have exactSize : sh.harvest.board.X.length≤sh.line.desk.shelf.axes.length :=
    ParityDefect.subset_bound (List.nodup_append.mp contact.exact.2.2.2.1).1
      (fun _ m=>contact.onShelf (List.mem_append_left _ m))
  have d:=(WordAudit.sizes legal).2.1
  have e:=(WordAudit.sizes legal).1
  omega

theorem actualPeel (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (legal : u.Legal) (re : Reach t sc u sh) (contact : sh.harvest.Contact sc u)
    (model : WordField.Model sh.line names top S)
    (decode : ∀i∈sh.line.desk.shelf.axes,Data H.main sh.line names i) (topFit : top≤physical u.n)
    (buffer : StencilRelink.Buffer t S (physical u.n) (width u.n) (StencilStartup.directory t u.n) X)
    (arrays : PortPeelABI.Input t (physical u.n) (StencilStartup.directory t u.n) ptr
      (sh.harvest.board.X.map names) (sh.harvest.board.Y.map names) X)
    (pre : Start (image t front back ret) u (pack ctrl X front.length) n) (retOk : ret≤n)
    (room : Small b (n+PortPeelLead.fee t (physical u.n) (width u.n) sh.harvest.board.X.length)) :
    ∃ Y xs j,Run C ⟨Ordinary.image b C u,weights⟩ (image t front back ret)
      (state C H (pack ctrl X front.length)) (.step (state C H (pack ctrl Y ret))) j ∧
      j≤PortPeelLead.fee t (physical u.n) (width u.n) sh.harvest.board.X.length+1 ∧
      PortPeelABI.Output t S (physical u.n) (width u.n) (StencilStartup.directory t u.n) ptr xs X Y ∧
      xs.Perm (sh.harvest.board.X.map (fun i=> (names i,names (sh.harvest.board.matching i)))) ∧
      PortPivotSeries.Legal (physical u.n) (FiveStore.eval S) xs ∧
      Start (image t front back ret) u (pack ctrl Y ret)
        (n+PortPeelLead.fee t (physical u.n) (width u.n) sh.harvest.board.X.length) := by
  obtain ⟨nd,small,pair⟩ := WordField.ContactPair.actualSupport contact model decode topFit
  have slots:5*(sh.harvest.board.X.map names).length+1≤2*physical u.n := by
    rw [List.length_map];exact hopWindow legal re contact
  obtain ⟨Y,xs,j,run,fee,out,perm,valid,restart⟩ := solveNative sc t C H weights front back buffer (PortDispatch.capacity u.n)
    arrays slots nd pair small pre retOk (by rwa [List.length_map])
  have namesInv (i : Nat) (mi : i∈sh.harvest.board.X) :
      WordField.ContactPair.inverse H.main (names i)=i := by
    unfold WordField.ContactPair.inverse
    rw [(decode i (contact.onShelf (List.mem_append_left _ mi))).inv]
    rfl
  have exactNames :
      ((sh.harvest.board.X.map names).map (fun i=>(i,WordField.ContactPair.physicalMate names
        (WordField.ContactPair.inverse H.main) sh.harvest.board.matching i)))=
      sh.harvest.board.X.map (fun i=>(names i,names (sh.harvest.board.matching i))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i mi
    simp only [Function.comp_apply,WordField.ContactPair.physicalMate,namesInv _ mi]
  rw [exactNames] at perm
  rw [List.length_map] at fee restart
  exact ⟨Y,xs,j,run,fee,out,perm,valid,restart⟩

#print axioms actualPeel
end WordRAM.FieldCPU.ContactPeel
