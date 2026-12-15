import WordAuditSweepMove
import WordAfterCutLeaves
import WordFieldTrieBuild
import WordFieldArena
namespace WordAudit.Sweep.Seed.Band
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

open WordAudit.Sweep.Seed (climb climbEq)
structure Walk (v N:Nat) (X Y:Tape F) (i:Nat):Prop where
  len:Y.ix 18=N
  dim:Y.ix 19=2*i
  ptr:Y.ix 25=X.ix 25+v*i
  cursor:Y.ix 22=i
  keep:∀j,j≠18 → j≠19 → j≠22 → j≠25→Y.ix j=X.ix j
  data:Y.mem=X.mem

def start (t:TensorBlocks.Table):List Atom:=[.mov 17 25,.mov 18 (StencilPort.header t),.set 19 0,
  .mov 25 (StencilPort.header t+5),.set 22 0]
def stride (v:Nat):List Atom:=.inc 22::.inc 19::.inc 19::climb v

theorem strideEq {v:Nat} (p:Walk v N X Y i):Walk v N X (after Y (stride v)) (i+1):=by
  have g:=climbEq v (after Y [.inc 22,.inc 19,.inc 19])
  refine ⟨(g.2.1 _ (by decide)).trans p.len,?_,g.1.trans ?_,(g.2.1 _ (by decide)).trans ?_,?_,
    g.2.2.trans p.data⟩
  · refine (g.2.1 19 (by decide)).trans ?_;change Y.ix 19+1+1=_;rw [p.dim];omega
  · change Y.ix 25+v=_
    rw [p.ptr,Nat.mul_succ,Nat.add_assoc]
  · change Y.ix 22+1=_
    rw [p.cursor]
  intro j h₀ h₁ h₂ h₃
  refine (g.2.1 _ h₃).trans ?_
  simp [after,act,setI,ParityMachine.put,h₁,h₂,p.keep j h₀ h₁ h₂ h₃]

def move (t:TensorBlocks.Table):StencilCode.Cmd:=
  StencilCode.block (start t) ;;ₜ .loop 22 18 (StencilCode.block (stride 29))

theorem strideRun (v:Nat) (X:Tape F):
    Runs (StencilCode.block (stride v)) X (after X (stride v)) (v+3):=by
  have h:=straight X (stride v)
  rw [show (stride v).length=v+3 by simp [stride,climb]] at h
  exact h

theorem moveEq (buf:Buffer tab S N w D X):
    ∃Y,Runs (move tab) X Y (34*N+6) ∧ Y.ix 19=2*N ∧ Y.ix 25=D+28*N ∧ Y.ix 17=X.ix 25 ∧
      (∀j,j≠17 → j≠18 → j≠19 → j≠22 → j≠25→Y.ix j=X.ix j) ∧ Y.mem=X.mem:=by
  let Z:=after X (start tab)
  have lo:=StencilQuiet.low tab
  have seed:Walk 29 N Z Z 0:=by
    refine ⟨?_,rfl,rfl,rfl,fun _ _ _ _ _=>rfl,rfl⟩
    simp [Z,start,after,act,setI,ParityMachine.put,show StencilPort.header tab≠17 by omega,buf.live.dim]
  obtain ⟨Y,ev,t⟩:=iterate (i:=22) (j:=18) (body:=StencilCode.block (stride 29))
    (n:=N) (k:=32) (fun j y=>Walk 29 N Z y j) seed (by
      intro i m Y p
      rw [p.cursor,p.len]
      exact ⟨m,after Y (stride 29),strideRun 29 Y,strideEq p⟩) (by
      intro Y p;rw [p.cursor,p.len])
  refine ⟨Y,((straight X (start tab)).seq ev).mono (by
    change 5+(N*(32+2)+1)≤_;omega),t.dim,?_,?_,?_,t.data⟩
  · have d:=buf.ptr
    rw [t.ptr]
    have h:Z.ix 25=X.ix (StencilPort.header tab+5):=by
      simp [Z,start,after,act,setI,ParityMachine.put,show StencilPort.header tab+5≠17 by omega,show StencilPort.header tab+5≠18 by omega,show StencilPort.header tab+5≠19 by omega]
    rw [h];omega
  · rw [t.keep 17 (by decide) (by decide) (by decide) (by decide)];rfl
  intro j e f a b c
  rw [t.keep j f a b c]
  simp [Z,start,after,act,setI,ParityMachine.put,e,f,a,b,c]

#print axioms moveEq
end WordAudit.Sweep.Seed.Band
