import WordAuditPairTraverse
import WordAuditPairSons
import WordAuditPairVisible
import WordGaugeUnary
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


open WordRAM.FieldCPU.DonorScan.Deck (Site)
def close:=finish (pickLive (.reg .dig) false) (.reg .hit)
def make (pc:Nat):List Code:=route pc++[.execute false children,.execute false close]

theorem generated (L:Lines b pc (make pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (width:2*grand u≤N) (sz:Small b (g+grand u)) (c:Lit S.env u x k name g)
    (room:∀j∈t.children,Small b (g+(grand u+j)+1)):
    ∃Y n,passage C I σ prog pc 0 8 S Y n ∧ n≤700+735*grand u+4803*t.children.length ∧
      Frame S.main Y.main ∧ Y.aux=S.aux ∧ Lit Y.env u x k name g ∧
      Half S.main Y.main N x.pre.line name Q g:=by
  have site:Site prog b pc (route pc++[.execute false children,.execute false close]):=⟨L.cap,L.line⟩
  have loc:Lines b pc (route pc) prog:=⟨site.left.cap,site.left.line⟩
  obtain ⟨V,f₁,run,c₁,fr,aux,lit,draft⟩:=traversed (C:=C) (I:=I) (σ:=σ) loc a v r w width sz c
  obtain ⟨M,f₂,kids,ft,full,c₂⟩:=collect_run lit.toBase a v r fr room draft
  let W:File b:={V with main:=M}
  have send:passage C I σ prog pc 6 7 V W (f₂+1):=
    Shuttle.pass (op:=.execute false children) L ⟨show 6<8 by decide,rfl⟩ (.execute kids)
  have all:=fr.trans ft
  have inside:Gets M V.env (pickLive (.reg .dig) false) (Q).t:=
    (Gets.link lit.toConst v.clock (Gets.register lit.key) r.sites.mem false).shift all
  have gate:Gets M V.env (.reg .hit) (Q).g:=Gets.register lit.gl
  obtain ⟨h,f₃,final,fg,half,c₃⟩:=finalize lit.toConst (a.shift all) S.aux r w
    (fun _ m=>physical r m) (gate_live r) full inside gate
  let Y:File b:={W with main:=h}
  have tail:passage C I σ prog pc 7 8 W Y (f₃+1):=
    Shuttle.pass (op:=.execute false close) L ⟨show 7<8 by decide,rfl⟩ (.execute final)
  have lo:360+2*load (pickLive (.reg .dig) false)+2*load (.reg .hit)≤605:=by decide
  exact ⟨Y,_,(run.andThen send).andThen tail,by omega,all.trans fg,aux,lit,half⟩

#print axioms generated
end WordAudit.Pairs.Build
