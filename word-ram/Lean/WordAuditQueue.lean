import WordAuditChildren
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

def queue (src:Nat):List Code:=[.lit .labels 1,.lit .scale (-1),.capture .width (.reg src),
  .capture .dig (.reg 14),.execute false list]

theorem assemble (L:Lines b pc (queue src) prog) (atPc:σ.pc.val=pc)
    (v:Tabs S.main N w) (d:Docket w) (mk:k∈w.cs)
    (space:Small b 66) (span:index σ src=N) (parent:index σ 14=k) :
    ∃Y q,Run C I prog ⟨σ,S⟩ (.step ⟨go σ (pc+5),Y⟩) q ∧
      Kept S.main Y.main ∧ Y.aux=S.aux ∧
      Output Y.main (w.cs.reverse.filter (asks w k)).reverse ∧
      q≤9+budget N w.cs.length (w.cs.reverse.filter (asks w k)).length:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  let D:=setReg B .width N
  let E:=setReg D .dig k
  have on:passage C I σ prog pc 0 1 S A 1:=
    Flat.Shuttle.pass (op:=.lit .labels 1) L ⟨by simp [queue],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have off:passage C I σ prog pc 1 2 A B 1:=
    Flat.Shuttle.pass (op:=.lit .scale (-1)) L ⟨by simp [queue],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have width:passage C I σ prog pc 2 3 B D 3:=
    Flat.Shuttle.grab (reg:=.width) L ⟨by simp [queue],rfl⟩ span
  have id:passage C I σ prog pc 3 4 D E 3:=
    Flat.Shuttle.grab (reg:=.dig) L ⟨by simp [queue],rfl⟩ parent
  have unit:atReg A.env .labels (1:Nat):=one_bound (space.down (by decide))
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=space.down (by decide:1≤66)
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have length:atReg D.env .width N:=one_bound (span ▸ (σ.ix (idx b src)).isLt)
  have dig:atReg E.env .dig k:=one_bound (parent ▸ (σ.ix (idx b 14)).isLt)
  obtain ⟨a,q,run,frame,output,fee⟩:=generate v (ρ:=E.env) ⟨⟨unit,neg,space⟩,length,dig⟩ d mk
  let Y:File b:={E with main:=a}
  have endAt:passage C I σ prog pc 4 5 E Y (q+1):=
    Flat.Shuttle.pass (op:=.execute false list) L ⟨by simp [queue],rfl⟩ (Do.execute run)
  have path:=(((on.andThen off).andThen width).andThen id).andThen endAt
  have pos:go σ (pc+0)=σ:=(WordAudit.Foreign.Merge.stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at path
  rw [pos] at path
  exact ⟨_,_,path,frame,rfl,output,by omega⟩

#print axioms assemble
end WordAudit.Nest
