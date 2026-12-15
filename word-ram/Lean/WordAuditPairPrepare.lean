import WordAuditPairLight
import WordAuditPairMake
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

open Chrono (tracks)
open Chrono.Tint (number)
def matrix (pc:Nat):List Code:=gather pc++(light++make (pc+11))

theorem prepared {l:BoardCalendar.Log F P}
    (X:Lines b pc (matrix pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (width:2*grand u≤N) (sz:Small b (l.offset+grand u)) (c:Arms S.env N k (grand u))
    (room:∀j∈t.children,Small b (l.offset+(grand u+j)+1))
    (z:Schur.Present S.main N x.pre.line x.book k name)
    (old:tracks S.main 0 N (number x.pre.line.desk)) (same:l.desk=x.pre.line.desk):
    ∃Y n,passage C I σ prog pc 0 19 S Y n ∧ n≤3712+60*N+735*grand u+4803*t.children.length ∧
      Frame S.main Y.main ∧ Y.aux=S.aux ∧ Lit Y.env u x k name l.offset ∧
      Half S.main Y.main N x.pre.line name Q l.offset:=by
  have site:Site prog b pc (gather pc++(light++make (pc+11))):=⟨X.cap,X.line⟩
  have gp:Lines b pc (gather pc) prog:=⟨site.left.cap,site.left.line⟩
  have lp:Lines b (pc+8) light prog:=⟨site.right.left.cap,site.right.left.line⟩
  have mp:Lines b (pc+11) (make (pc+11)) prog:=⟨site.right.right.cap,site.right.right.line⟩
  obtain ⟨V,f₁,e₁,c₁,h₁,u₁,s₁,m₁⟩:=maxLoaded (C:=C) (I:=I) (σ:=σ) gp old c
  have off:peak (number x.pre.line.desk) N=l.offset:=by
    rw [←same];exact offset l (by rw [same];exact a.live)
  rw [off] at m₁
  obtain ⟨B,f₂,e₂,c₂,h₂,u₂,s₂⟩:=lighted (C:=C) (I:=I) (σ:=σ) lp r (name:=name)
    (by rw [h₁];exact z) s₁ m₁
  have main:=h₂.trans h₁
  have aux:=u₂.trans u₁
  obtain ⟨Y,f₃,e₃,c₃,h₃,u₃,s₃,m₃⟩:=generated (C:=C) (I:=I) (σ:=σ) mp
    (S:=B) (name:=name) (by rw [main];exact a) (by rw [main];exact v)
    r (by rw [aux];exact w) width sz s₂ room
  rw [main] at m₃ h₃
  have run:passage C I σ prog pc 8 11 V B f₂:=e₂
  have tail:passage C I σ prog pc 11 19 B Y f₃:=e₃
  exact ⟨Y,_,(e₁.andThen run).andThen tail,by omega,h₃,u₃.trans aux,s₃,m₃⟩
#print axioms prepared
end WordAudit.Pairs.Build
