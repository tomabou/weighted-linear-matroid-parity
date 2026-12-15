import WordAuditPopStack
import WordAuditPopIX
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


open Ordinary Flat.Freeze
open Probe (index Lines)
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {f pc src:Nat} {C:Codec F f}
    {I:InputROM b f} {S:File b} {σ:Ordinary.State b f} {prog:List Code}



variable {stop:Nat}
def gate (stop:Nat):List Code:=[.lit .labels 1,.lit .scale (-1),.branch keyAt .zero stop,
  .compute false .ti popSlot,.execute false eraseSlot]

theorem prep (L:Lines b pc (gate stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66) :
    ∃B,Run C I prog ⟨σ,S⟩ (.step ⟨go σ (pc+2),B⟩) 2 ∧ Const B.env ∧ B.main=S.main ∧ B.aux=S.aux:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  have on:passage C I σ prog pc 0 1 S A 1:=
    Flat.Shuttle.pass (op:=.lit .labels 1) L ⟨by simp [gate],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have off:passage C I σ prog pc 1 2 A B 1:=
    Flat.Shuttle.pass (op:=.lit .scale (-1)) L ⟨by simp [gate],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have unit:atReg A.env .labels (1:Nat):=one_bound (space.down (by decide))
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=space.down (by decide:1≤66)
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have path:=on.andThen off
  have pos:go σ (pc+0)=σ:=(WordAudit.Foreign.Merge.stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at path
  rw [pos] at path
  exact ⟨_,path,⟨unit,neg,space⟩,rfl,rfl⟩

theorem drained (L:Lines b pc (gate stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66)
    (out:Output S.main []) :
    ∃B,Run C I prog ⟨σ,S⟩ (.step ⟨go σ stop,B⟩) 75 ∧ B.main=S.main ∧ B.aux=S.aux:=by
  obtain ⟨B,init,c,main,aux⟩:=prep (C:=C) (I:=I) (S:=S) L atPc space
  rw [←main] at out
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+2)) (H:=B) (target:=stop)
    (keyRead out c) Eval.zero
  unfold Native.chosen at ev
  rw [ite_eq_left (by decide)] at ev
  have cap:Small b (pc+5):=L.cap
  have addr:(go σ (pc+2)).pc.val=pc+2:=idx_eq (cap.down (by omega))
  refine ⟨_,init.append (q:=73) (.one ?_),main,aux⟩
  unfold Native.Tick fetch
  dsimp only
  rw [addr,L.line 2 (show 2<5 by decide)]
  exact ev

theorem takeOne (L:Lines b pc (gate stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66)
    (out:Output S.main (xs++[j])) :
    ∃Y,Run C I prog ⟨σ,S⟩ (.step ⟨go σ (pc+5),Y⟩) 351 ∧
      Kept S.main Y.main ∧ Y.aux=S.aux ∧ Output Y.main xs ∧
      atReg Y.env .ti j ∧ atReg Y.env .scale (-1) ∧ get Y.main .gram 8 23 xs.length=j ∧
      ∀i,get Y.main .gram 8 22 i=get S.main .gram 8 22 i:=by
  obtain ⟨B,init,c,main,aux⟩:=prep (C:=C) (I:=I) (S:=S) L atPc space
  rw [←main] at out
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+2)) (H:=B) (target:=stop)
    (keyRead out c) Eval.zero
  unfold Native.chosen at ev
  rw [ite_eq_right (by simp;omega)] at ev
  have branch:passage C I σ prog pc 2 3 B B 73:=
    Flat.Shuttle.pass (op:=.branch keyAt .zero stop) L ⟨by simp [gate],rfl⟩ ev
  have sel:=popEval out c
  let D:=setReg B .ti j
  have c':Const D.env:=⟨c.one,c.neg,c.space⟩
  have read:passage C I σ prog pc 3 4 B D 137:=
    Flat.Shuttle.pass (op:=.compute false .ti popSlot) L ⟨by simp [gate],rfl⟩ (Do.compute sel sel.fits)
  obtain ⟨a,write,frame,rest,last,fixed⟩:=eraseEval out c'
  let E:File b:={D with main:=a}
  have step:passage C I σ prog pc 4 5 D E 139:=
    Flat.Shuttle.pass (op:=.execute false eraseSlot) L ⟨by simp [gate],rfl⟩ (Do.execute write)
  rw [main] at frame fixed
  have hit:atReg D.env .ti j:=one_bound sel.fits
  exact ⟨_,init.append ((branch.andThen read).andThen step),frame,aux,rest,hit,c.neg,last,fixed⟩

#print axioms drained
#print axioms takeOne
end WordAudit.Nest
