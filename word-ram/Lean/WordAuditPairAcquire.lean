import WordAuditPairMax
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}




open WordBootAuxCPU (atPC)
open Probe (index)

def getArms :List Code:=
  [.lit .labels 1,.lit .scale (-1),.capture .dig (.reg 14),.capture .width (.reg 19),.capture .terms (.reg 16)]

theorem acquire (L:Lines b pc getArms prog) (start:σ.pc.val=pc)
    (size:Small b 66) (key:index σ 14=k) (span:index σ 19=N) (reserve:index σ 16=g) :
    ∃Y,Run C I prog ⟨σ,S⟩ (.step (atPC σ Y (pc+5))) 11 ∧
      Arms Y.env N k g ∧ Y.main=S.main ∧ Y.aux=S.aux:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  let D:=setReg B .dig k
  let E:=setReg D .width N
  let Y:=setReg E .terms g
  have one:Small b 1:=size.down (by decide)
  have sd:Small b k:=key ▸ (σ.ix (idx b 14)).isLt
  have sn:Small b N:=span ▸ (σ.ix (idx b 19)).isLt
  have sg:Small b g:=reserve ▸ (σ.ix (idx b 16)).isLt
  have a:passage C I σ prog pc 0 1 S A 1:=
    Shuttle.pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have b₀:passage C I σ prog pc 1 2 A B 1:=
    Shuttle.pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have c:passage C I σ prog pc 2 3 B D 3:=Shuttle.grab L ⟨by decide,rfl⟩ key
  have u₀:passage C I σ prog pc 3 4 D E 3:=Shuttle.grab L ⟨by decide,rfl⟩ span
  have v₀:passage C I σ prog pc 4 5 E Y 3:=Shuttle.grab L ⟨by decide,rfl⟩ reserve
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=one
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have cnt:atReg A.env .labels (1:Nat):=one_bound one
  have kd:atReg D.env .dig k:=one_bound sd
  have w:atReg E.env .width N:=one_bound sn
  have path:=(((a.andThen b₀).andThen c).andThen u₀).andThen v₀
  have eq:go σ (pc+0)=σ:=by
    have p:idx b pc=σ.pc:=Fin.ext ((idx_eq (L.cap.down (by omega))).trans start.symm)
    simp only [go,Nat.add_zero,p]
  unfold passage at path
  rw [eq] at path
  exact ⟨Y,path,⟨⟨⟨cnt,neg,size⟩,w,kd⟩,one_bound sg⟩,rfl,rfl⟩
#print axioms acquire
end WordAudit.Pairs.Build
