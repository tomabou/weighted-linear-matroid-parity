import WordAuditResult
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


def commit (flag:Bool) (stop:Nat):List Code:=[.lit .labels 1,.lit .scale (-1),.capture .ti (.reg 20),
  .execute false (flush flag),.ordinary (.jump stop)]
variable {flag:Bool} {r₀:Option Nat}
theorem commitPrep (L:Lines b pc (commit flag stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66) :
    ∃B,Run C I prog ⟨σ,S⟩ (.step ⟨go σ (pc+2),B⟩) 2 ∧ Const B.env ∧ B.main=S.main ∧ B.aux=S.aux:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  have on:passage C I σ prog pc 0 1 S A 1:=
    Flat.Shuttle.pass (op:=.lit .labels 1) L ⟨by simp [commit],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have off:passage C I σ prog pc 1 2 A B 1:=
    Flat.Shuttle.pass (op:=.lit .scale (-1)) L ⟨by simp [commit],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have unit:atReg A.env .labels (1:Nat):=one_bound (space.down (by decide))
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=space.down (by decide:1≤66)
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have path:=on.andThen off
  have pos:go σ (pc+0)=σ:=(WordAudit.Foreign.Merge.stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at path
  rw [pos] at path
  exact ⟨_,path,⟨unit,neg,space⟩,rfl,rfl⟩


theorem commit_ok (L:Lines b pc (commit r₀.isSome stop) prog)
    (atPc:σ.pc.val=pc) (space:Small b 66)
    (out:Output S.main xs) (last:get S.main .gram 8 23 xs.length=j)
    (amount:∀i,r₀=some i→index σ 20=i) (small:Small b (encode r₀)) :
    ∃Y q,Run C I prog ⟨σ,S⟩ (.step ⟨go σ stop,Y⟩) q ∧ q≤206 ∧
      Result S.main Y.main j r₀ ∧ Y.aux=S.aux ∧ Output Y.main xs:=by
  obtain ⟨B,init,c,main,aux⟩:=commitPrep (C:=C) (I:=I) (S:=S) L atPc space
  rw [←main] at out last
  let D:=setReg B .ti (index σ 20)
  have read:passage C I σ prog pc 2 3 B D 3:=
    Flat.Shuttle.grab (reg:=.ti) L ⟨by simp [commit],rfl⟩ rfl
  have c':Const D.env:=⟨c.one,c.neg,c.space⟩
  have logged (i:Nat) (hit:r₀=some i) : atReg D.env .ti i:=by
    rw [←amount i hit]
    exact one_bound (σ.ix (idx b 20)).isLt
  obtain ⟨a,q,write,bound,frame,rest⟩:=flush_ok out last c' logged small
  let E:File b:={D with main:=a}
  have step:passage C I σ prog pc 3 4 D E (q+1):=
    Flat.Shuttle.pass (op:=.execute false (flush r₀.isSome)) L ⟨by simp [commit],rfl⟩ (Do.execute write)
  have cap:Small b (pc+5):=L.cap
  have jump:Native.Tick C I prog ⟨go σ (pc+4),E⟩ (.step ⟨go σ stop,E⟩) 1:=
    L.issue (i:=4) (op:=.jump stop) (show 4<5 by decide) (idx_eq (cap.down (by omega))) rfl rfl
  rw [main] at frame
  exact ⟨_,_,(init.append (read.andThen step)).append (.one jump),by omega,frame,aux,rest⟩

#print axioms commit_ok
end WordAudit.Nest
