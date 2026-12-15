import WordAuditPairMax
import WordAuditPairRead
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




def light :List Code:=
  [.compute false .outer (Schur.named Schur.crown),.compute false .tj (Schur.named Schur.tipExpr),
   .compute false .hit Schur.crown]

theorem lighted (L:Lines b pc light prog) (r:Realized sc u x k t)
    (z:Schur.Present S.main N x.pre.line x.book k name)
    (c:Arms S.env N k (grand u)) (off:atReg S.env .blocks g):
    ∃Y m,passage C I σ prog pc 0 3 S Y m ∧ m≤3000 ∧ Y.main=S.main ∧
      Y.aux=S.aux ∧ Lit Y.env u x k name g:=by
  let B:=setReg S .outer (name (entry x k))
  let J:=setReg B .tj (name (x.book.tip k))
  let Y:=setReg J .hit (entry x k)
  have a:=r.pre.state.mounted.st
  have mk:=r.sites.mem
  have pay:=r.sites.pay
  have cb:Const B.env:=⟨c.one,c.neg,c.space⟩
  have cj:Const J.env:=⟨c.one,c.neg,c.space⟩
  have mem:(Q).t∈(Q).ports:=Tiles.listed.mpr ⟨r.sites.lay.tip,.inl rfl⟩
  have row:Reads S.main S.env (Schur.named Schur.crown) (name (entry x k)):=
    Schur.field c.toConst 13 (by decide) (z.unpack c.toConst a mk pay).2.2.2 (z.fwd _ (gate_live r))
  have tip:Reads B.main B.env (Schur.named Schur.tipExpr) (name (x.book.tip k)):=
    Schur.field cb 13 (by decide) (z.unpack cb a mk pay).2.1 (z.fwd _ (physical r mem))
  have gate:Reads J.main J.env Schur.crown (entry x k):=(z.unpack cj a mk pay).2.2.2
  obtain ⟨n₁,u₁,v₁⟩:=row
  obtain ⟨n₂,u₂,v₂⟩:=tip
  obtain ⟨n₃,u₃,v₃⟩:=gate
  have α:passage C I σ prog pc 0 1 S B (n₁+2):=Shuttle.pass
    (op:=.compute false .outer (Schur.named Schur.crown)) L ⟨by decide,rfl⟩ (.compute u₁ u₁.fits)
  have β:passage C I σ prog pc 1 2 B J (n₂+2):=Shuttle.pass
    (op:=.compute false .tj (Schur.named Schur.tipExpr)) L ⟨by decide,rfl⟩ (.compute u₂ u₂.fits)
  have γ:passage C I σ prog pc 2 3 J Y (n₃+2):=Shuttle.pass
    (op:=.compute false .hit Schur.crown) L ⟨by decide,rfl⟩ (.compute u₃ u₃.fits)
  have ap:atReg B.env .outer (name (entry x k)):=one_bound
    (show Small b (name (entry x k)) from u₁.fits)
  have tp:atReg J.env .tj (name (x.book.tip k)):=one_bound
    (show Small b (name (x.book.tip k)) from u₂.fits)
  have gl:atReg Y.env .hit (entry x k):=one_bound
    (show Small b (entry x k) from u₃.fits)
  have bound:load (Schur.named Schur.crown)+load (Schur.named Schur.tipExpr)+load Schur.crown≤2994:=by decide
  exact ⟨Y,_,(α.andThen β).andThen γ,by omega,rfl,rfl,
    ⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,off⟩,ap,tp,c.parent,gl⟩⟩
#print axioms lighted
end WordAudit.Pairs.Build
