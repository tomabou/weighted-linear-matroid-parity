import WordAuditSweepFire
import WordFieldTrieBuild
import WordFieldArena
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

def climb (d:Nat):=List.replicate d (Atom.inc 25)

theorem climbEq (d:Nat) (X:Tape F):
    (after X (climb d)).ix 25=X.ix 25+d ∧
    (∀i,i≠25→(after X (climb d)).ix i=X.ix i) ∧ (after X (climb d)).mem=X.mem:=by
  induction d generalizing X with
  | zero=>simp [climb,after]
  | succ d ih=>
    have sum:=ih (act X (.inc 25))
    rw [climb,List.replicate_succ,after]
    refine ⟨sum.1.trans ?_,fun i e=>(sum.2.1 i e).trans ?_,sum.2.2⟩
    · change X.ix 25+1+d=_;omega
    simp [act,setI,ParityMachine.put,e]

structure Walk (v N:Nat) (X Y:Tape F) (i:Nat):Prop where
  len:Y.ix 19=N
  ptr:Y.ix 25=X.ix 25+v*i
  cursor:Y.ix 22=i
  keep:∀j,j≠19 → j≠22 → j≠25→Y.ix j=X.ix j
  data:Y.mem=X.mem

def start (t:TensorBlocks.Table):List Atom:=[.mov 19 (StencilPort.header t),
  .mov 25 (StencilPort.header t+5),.set 22 0]
def stride (v:Nat):List Atom:=.inc 22::climb v

theorem strideEq {v:Nat} (p:Walk v N X Y i):Walk v N X (after Y (stride v)) (i+1):=by
  have g:=climbEq v (act Y (.inc 22))
  refine ⟨(g.2.1 _ (by decide)).trans p.len,g.1.trans ?_,(g.2.1 _ (by decide)).trans ?_,?_,
    g.2.2.trans p.data⟩
  · change Y.ix 25+v=_
    rw [p.ptr,Nat.mul_succ,Nat.add_assoc]
  · change Y.ix 22+1=_
    rw [p.cursor]
  intro j h₁ h₂ h₃
  refine (g.2.1 _ h₃).trans ?_
  simp [act,setI,ParityMachine.put,h₂,p.keep j h₁ h₂ h₃]

def move (t:TensorBlocks.Table):StencilCode.Cmd:=
  StencilCode.block (start t) ;;ₜ .loop 22 19 (StencilCode.block (stride 61))

theorem strideRun (v:Nat) (X:Tape F):
    Runs (StencilCode.block (stride v)) X (after X (stride v)) (v+1):=by
  have h:=straight X (stride v)
  rw [show (stride v).length=v+1 by simp [stride,climb]] at h
  exact h

theorem moveEq (buf:Buffer tab S N w D X):
    ∃Y,Runs (move tab) X Y (64*N+4) ∧ Y.ix 19=N ∧ Y.ix 25=D+60*N ∧
      (∀j,j≠19 → j≠22 → j≠25→Y.ix j=X.ix j) ∧ Y.mem=X.mem:=by
  let Z:=after X (start tab)
  have lo:=StencilQuiet.low tab
  have seed:Walk 61 N Z Z 0:=by
    refine ⟨?_,rfl,rfl,fun _ _ _ _=>rfl,rfl⟩
    exact buf.live.dim
  obtain ⟨Y,ev,t⟩:=iterate (i:=22) (j:=19) (body:=StencilCode.block (stride 61))
    (n:=N) (k:=62) (fun j y=>Walk 61 N Z y j) seed (by
      intro i m Y p
      rw [p.cursor,p.len]
      exact ⟨m,after Y (stride 61),strideRun 61 Y,strideEq p⟩) (by
      intro Y p;rw [p.cursor,p.len])
  refine ⟨Y,((straight X (start tab)).seq ev).mono (by
    change 3+(N*(62+2)+1)≤_;omega),t.len,?_,?_,t.data⟩
  · have d:=buf.ptr
    rw [t.ptr]
    have h:Z.ix 25=X.ix (StencilPort.header tab+5):=by
      simp [Z,start,after,act,setI,ParityMachine.put,show StencilPort.header tab+5≠19 by omega]
    rw [h];omega
  intro j a b c
  rw [t.keep j a b c]
  simp [Z,start,after,act,setI,ParityMachine.put,a,b,c]

#print axioms moveEq
end WordAudit.Sweep.Seed
