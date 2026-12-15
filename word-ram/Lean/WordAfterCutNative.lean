import WordAfterCutProgram
namespace WordRAM.Native.Pane.AfterCut
open WordAudit.Foreign.Weave
open Lean.Grind ParityCode ForestLine.Executable
open WordRAM Native Ordinary FieldCPU Low32
open _root_.WordRAM.Native.Probe (Lines index)
open _root_.WordRAM.FieldCPU.Arena (liftTape preserve pinned)
open RollCode (pack Tape)
open StencilRelink (Buffer)
open StencilPort (header)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n D N top tip p w pc j i:Nat} {C:Codec F f} {I:InputROM b f} {u:Input F P} {sc:Scalars P}
  {y:Frontline F P} {name:Nat→Nat} {H J:File b} {T:TensorBlocks.Table} {X Y:Tape F}
  {S:FiveStore.Store F} {ctrl:Ctrl F P} {prog:List Code} {σ τ:State b f} {rev:Bool} {s t:Slots}
open _root_.WordRAM.FieldCPU.Repair.Reseat (At)
open WordAudit.Sweep.Seed (launch work warm)
open WordBootGate (save captureAt ownEnv)
variable {k a d r z:Nat} {G:Ctrl F P} {plot:Plot} {hot:Bool}

def room (n N:Nat):=n+27+work N+6*N
def charge (N:Nat):=3+27+(work N+1)+((cost N+2)*N+1)

structure Done (H J:File b) (N:Nat):Prop extends Banked (save H .terms N) J where
  cfg:Const J.env
  num:atReg J.env .terms N

theorem Done.keep₀ (e:Done H J N) (r:Reg) (g:r≠.old) (m:r≠.inner) (v:r≠.outer) (q:r≠.terms):
    J.env r=H.env r:=by
  rw [e.keep _ g m v]
  simp only [save,WordRAM.bind,ite_eq_right q]

theorem native (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (loc:At pc (program T pc) prog) (start:Start prog u (pack ctrl X pc) n)
    (sp:Small b (room n N)) (endAt:pc+length T≤n)
    (buf:Buffer T S N w D X) (high:D+62*N≤X.ix (header T+1))
    (wall:header T+5≤D) (ls:42≤D+11*N) (cfg:Const H.env)
    (setup:Setup X.ix D N top a d r z hot) (scheme:Scheme X.ix D N top a d r z hot y name)
    (cards:Cards H.main N top tip p rev y name):
    ∃Y J q,Run C (env C u weights) prog (state C H (pack ctrl X pc))
        (.step (state C J (pack ctrl Y (pc+length T)))) q ∧ q≤charge N ∧
      Directory b (room n N) D N Y y name ∧ Start prog u (pack ctrl Y (pc+length T)) (room n N) ∧
      Buffer T S N w D Y ∧ Y.mem=X.mem ∧ Done H J N ∧
      ∀i,(i<10∨26<i)→(i<D+11*N∨D+16*N≤i)→(i<D+60*N∨D+62*N≤i)→Y.ix i=X.ix i:=by
  unfold room at sp
  have sn:Small b n:=sp.down (by omega)
  obtain ⟨loc₀,loc₁,loc₂,loc₃⟩:=positions loc (sn.down endAt)
  unfold length at endAt
  let R:=save H .terms N
  obtain ⟨e₀,s₀,c,num⟩:=first C (env C u weights) H loc₀ start sn (by omega) cfg setup.dim
  obtain ⟨t,step,ready,keep₁⟩:=patched setup scheme
  let A:=ixTape X t
  have lo:=StencilQuiet.low T
  have base:=scheme.lo
  obtain ⟨j,e₁,fee₁,s₁⟩:=drawTape C (env C u weights) R step loc₁ s₀
    (sn.down (by have:=patchPeak;omega)) (sp.down (by omega)) (by rw [patchWide];omega)
  rw [patchWide] at e₁ s₁
  have hi:D+62*N≤A.ix (header T+1):=by
    change D+62*N≤t (header T+1)
    rw [keep₁ _ (by omega) (by omega) (by omega) (by omega)]
    exact high
  have old:Buffer T S N w D A:=by
    refine preserve (Y:=A) buf ?_ rfl
    intro i h
    unfold pinned at h
    exact keep₁ _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Z,k,e₂,fee₂,s₂,buf₂,rest,_,tab⟩:=warm sc C weights R loc₂ s₁
    (sp.down (by omega)) (by unfold loadAt;omega) old hi (by omega)
  have hZ:D+62*N≤Z.ix (header T+1):=by
    rw [rest.keep _ (by omega) (by omega) (by omega)]
    exact hi
  have pZ:Ready Z.ix D N y name:=by
    refine ready.move (rest.keep _ (by decide) (by decide) (by omega))
      (rest.keep _ (by decide) (by decide) (by omega)) ?_
    intro i a b
    exact rest.keep i (by omega) (by omega) (by omega)
  obtain ⟨Y,J,q,e₃,fee₃,dir,s₃,buf₃,mem,done,keep₃⟩:=
    runTape (H:=R) (C:=C) (I:=env C u weights) loc₃ s₂ sp (by unfold loadAt;omega)
      buf₂ hZ ls pZ cards num c tab
  rw [show loadAt T pc+28=pc+length T by unfold loadAt length;omega] at e₃ s₃
  refine ⟨Y,J,_,((e₀.append e₁).append e₂).append e₃,by unfold charge;omega,
    dir,s₃,buf₃,mem.trans rest.mem,⟨done,done.cfg c,done.num num⟩,?_⟩
  intro i a b d
  exact (keep₃ i (by omega) (by omega)).trans ((rest.keep _ (by omega) (by omega) d).trans
    (keep₁ i (by omega) (by omega) (by omega) (by omega)))

#print axioms native
end WordRAM.Native.Pane.AfterCut
