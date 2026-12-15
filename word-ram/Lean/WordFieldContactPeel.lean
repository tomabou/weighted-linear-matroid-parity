import WordFieldContactSupport
import WordFieldLink
import PortPeelLead
import PortPivotPeel

/-! Native contact support solver: a finite, relocation-independent
numeric peel program reads actual physical side streams and the live
field buffer, and writes the uniquely determined pairing in the
ordinary pivot queue. No proposed pairs/order enter the program. -/
namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open RollCode (Tape pack)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open StencilPivotQueue (Pairs)
set_option maxRecDepth 9000
set_option maxHeartbeats 680000
set_option linter.unusedSectionVars false

theorem peelClean (t : TensorBlocks.Table) (c : PeelCode.Cmd) (pc : Nat) : clean (PeelMachine.emit t c pc) := by
  induction c generalizing pc with
  | atom op => exact clean.one (by cases op <;> rfl)
  | probe up d =>
    exact (stencil (PeelProbe.sense t) pc).cat ((clean.one rfl).cat (clean.one (by cases up <;>rfl)))
  | seq a b ha hb => exact (ha _).cat (hb _)
  | loop i j c h => exact (h _).loop _ _ _ _

theorem codeClean (t : TensorBlocks.Table) (pc : Nat) : clean (PortPeelLead.code t pc) :=
  (peelClean t PeelSolve.cmd pc).cat (stencil _ _)

def image (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :=
  front++(PortPeelLead.code t front.length).map Code.ordinary++[Code.ordinary (.jump ret)]++back

theorem eraseImage (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :
    erase (image t front back ret)=
      erase front++PortPeelLead.code t (erase front).length++(.jump ret::erase back) := by
  simp only [show (erase front).length=front.length from List.length_map _,image,List.append_assoc]
  have eq:=shrink (codeClean t front.length)
  unfold erase at eq ⊢
  simp only [List.map_append,List.map_cons,List.map_nil,eq]
  rfl

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {b f n N w D ptr ret : Nat} {ctrl : Ctrl F P}
  {X : Tape F} {S : FiveStore.Store F} {R K : List Nat} {mate : Nat→Nat}

theorem solveNative (sc : Scalars P) (t : TensorBlocks.Table) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (buf : Buffer t S N w D X) (square : N≤64*w*w)
    (input : PortPeelABI.Input t N D ptr R K X) (slots : 5*R.length+1≤2*N)
    (nd : (R++K).Nodup) (unique : ParityNonzero.Only (eval S) R K mate)
    (bounded : ∀i∈R++K,i<N)
    (pre : Start (image t front back ret) u (pack ctrl X front.length) n) (retOk : ret≤n)
    (room : Small b (n+PortPeelLead.fee t N w R.length)) :
    ∃ Y xs j,Run C ⟨Ordinary.image b C u,weights⟩ (image t front back ret)
      (state C H (pack ctrl X front.length)) (.step (state C H (pack ctrl Y ret))) j ∧
      j≤PortPeelLead.fee t N w R.length+1 ∧
      PortPeelABI.Output t S N w D ptr xs X Y ∧
      xs.Perm (R.map (fun i=> (i,mate i))) ∧ PortPivotSeries.Legal N (eval S) xs ∧
      Start (image t front back ret) u (pack ctrl Y ret) (n+PortPeelLead.fee t N w R.length) := by
  obtain ⟨xs,p,found,exactPairs,_,legal⟩ := PortPivotPeel.exact nd unique bounded
  obtain ⟨Y,j,seg,fee,out⟩:=PortPeelLead.segment sc u ctrl (erase front) (.jump ret::erase back)
    buf square input slots nd unique bounded found
  rw [←eraseImage] at seg
  simp only [show (erase front).length=front.length from List.length_map _] at seg
  obtain ⟨ready,run⟩:=carry (C:=C) (H:=H) (weights:=weights) (k:=1) seg pre (room.down (by omega))
  have pc := ready.moves.1
  change front.length+PortPeelLead.size t≤n+j at pc
  have line : (image t front back ret).getD (front.length+PortPeelLead.size t) (.ordinary .abort)=.ordinary (.jump ret) := by
    let lead:=front++(PortPeelLead.code t front.length).map Code.ordinary
    have len : lead.length=front.length+PortPeelLead.size t := by simp [lead,PortPeelLead.length]
    rw [←len]
    change (lead++[Code.ordinary (.jump ret)]++back).getD lead.length (.ordinary .abort)=_
    simp [List.append_assoc,List.getD]
  have jump:=WordBootAuxCPU.jumpAt (C:=C) (I:=⟨Ordinary.image b C u,weights⟩)
    (H:=H) (σ:=lower b C (pack ctrl Y ret)) (room.down (by omega)) line
  refine ⟨Y,xs,j+1,run (.one jump),by omega,out,exactPairs,legal,?_⟩
  have grow (v : Nat) (h : v≤n+j) : v≤n+PortPeelLead.fee t N w R.length := by omega
  exact ⟨⟨by change ret≤_;omega, fun i=>grow _ (ready.moves.2 i)⟩,grow _ ready.prog,
    grow _ ready.rows,grow _ ready.pairs,grow _ ready.columns⟩

#print axioms solveNative
end WordRAM.FieldCPU.ContactPeel
