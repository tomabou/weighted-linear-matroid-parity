import WordAuditSweepMove
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

def launch (t:TensorBlocks.Table):StencilCode.Cmd:=move t ;;ₜ FieldCPU.Trie.code
def work (N:Nat):=76*N+10

structure Retain (N D:Nat) (X Y:Tape F):Prop where
  keep:∀i,i≠19 → (i<22∨25<i) → (i<D+60*N ∨ D+62*N≤i) → Y.ix i=X.ix i
  mem:Y.mem=X.mem

theorem bootstrap (buf:Buffer tab S N w D X) (high:D+62*N≤X.ix (StencilPort.header tab+1))
    (room:Small b (D+62*N)) (low:42≤D+60*N):
    ∃Y,Runs (launch tab) X Y (work N) ∧
      Buffer tab S N w D Y ∧ Retain N D X Y ∧ Y.ix 19=N ∧
      Sweep.Table b (D+60*N) N Y:=by
  obtain ⟨Z,r₁,dim,base,keep,data⟩:=moveEq buf
  obtain ⟨Y,r₂,p⟩:=FieldCPU.Trie.build low dim base
  have rest:Retain N D X Y:=by
    refine ⟨?_,p.same.trans data⟩
    intro i ni l e
    exact (p.keep i (by unfold spare;omega) (by unfold outside;omega)).trans
      (keep i ni (by omega) (by omega))
  have cap:=StencilQuiet.low tab
  have floor:=StencilShearOne.big buf
  have ok:Buffer tab S N w D Y:=by
    refine preserve buf (fun i pin=>rest.keep i ?_ ?_ ?_) rest.mem
    all_goals unfold pinned at pin;omega
  have top:Y.ix 19=N:=
    (p.keep 19 (by unfold spare;decide) (by unfold outside;omega)).trans dim
  have src:Y.ix 25=D+60*N:=
    (p.keep 25 (by unfold spare;decide) (by unfold outside;omega)).trans base
  exact ⟨Y,(r₁.seq r₂).mono (by unfold work;omega),ok,rest,top,low,
    room.down (by omega),room.down (by omega),src,p.node,p.leaf⟩

theorem warm (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (loc:FieldCPU.Site prog (launch tab) pc stop) (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+work N)) (endAt:stop≤n) (buf:Buffer tab S N w D X)
    (high:D+62*N≤X.ix (StencilPort.header tab+1)) (low:42≤D+60*N):
    ∃Y k,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl Y stop))) k ∧ k≤work N+1 ∧
      Start prog u (pack ctrl Y stop) (n+work N) ∧
      Buffer tab S N w D Y ∧ Retain N D X Y ∧ Y.ix 19=N ∧
      Sweep.Table b (D+60*N) N Y:=by
  obtain ⟨front,back,rfl,rfl⟩:=loc
  have hi:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  obtain ⟨Y,exec,b',rest,dim,fresh⟩:=bootstrap buf high (sp.down (by omega)) low
  obtain ⟨j,le,post,run⟩:=FieldCPU.run sc C H weights front back stop exec boot sp
  have p:=stepPC (j:=work N-j) post (ret:=stop) (by omega)
  rw [show n+j+(work N-j)=n+work N by omega] at p
  exact ⟨Y,_,run,by omega,p,b',rest,dim,fresh⟩

#print axioms warm
end WordAudit.Sweep.Seed
