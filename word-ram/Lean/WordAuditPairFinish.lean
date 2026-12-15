import WordAuditPairSupply
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} {M:Nat→Nat}

def finish (head:Nat):List Native.Code:=supply head++applyPair

theorem runFinish {head:Nat} (L:Lines b pc (finish head) prog)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (c:Const H.env) (sz:index σ head=N) (bit:index σ 21=v)
    (vis:Present H.main N X w k name) (answer:get H.main .gram 8 10 (w.tip k)=j)
    (same:l.desk=X.desk)
    (orientation:pick v g₀ j=(e,p))
    (track:Chrono.tracks H.main 0 N M)
    (covered:∀i,X.desk.s.g.role i=.plus→Chrono.Seen M N (X.desk.s.g.block i+1))
    (physical:Chrono.Trail.Narrow H.main q l.offset)
    (bound:w.stalk k<N) (len:q.units.length≤N)
    (cash:Station.Cascade (l.before (a.shiftBoard δ) δ) (a.shiftBoard δ)
      k g₀ p₀ mk sc δ q pool e p xs cells G t' d' out):
    let Z:=((l.before (a.shiftBoard δ) δ).openArm (a.shiftBoard δ) k mk δ q pool p₀ p xs).shade cells
    ∃(Y:File b) (fee:Nat),passage C I σ prog pc 0 11 H Y fee ∧ fee≤891*N+4105 ∧
      Chrono.Tint.Entry.Delta H.main Y.main ∧ Y.aux=H.aux ∧ Const Y.env ∧
      Chrono.Relay.Live Y.main N Z.desk.s ∧ Wired Y.main Z.desk.s:=by
  have site:Site prog b pc (supply head++applyPair):=⟨L.cap,L.line⟩
  have loc:Lines b pc (supply head) prog:=⟨site.left.cap,site.left.line⟩
  have tail:Lines b (pc+6) applyPair prog:=⟨site.right.cap,site.right.line⟩
  obtain ⟨A,fee,step,price,m,aux,ready⟩:=supplied (C:=C) (I:=I) loc a mk pay c sz bit vis answer
  rw [orientation] at ready
  let s:=l.before (a.shiftBoard δ) δ
  have base:Chrono.Relay.Live H.main N l.desk.s:=by rw [same];exact vis.alive
  have base':Chrono.Relay.Live A.main N s.desk.s:=by
    rw [m]
    exact ⟨base.toTable,base.valid,base.room⟩
  have wires:Wired A.main l.desk.s:=by rw [m,same];exact vis.wired
  have wk:Wired A.main s.desk.s:=wires
  have use:∀i,l.desk.s.g.role i=.plus→Chrono.Seen M N (l.desk.s.g.block i+1):=by rw [same];exact covered
  have list:Chrono.tracks A.main 0 N M:=by rw [m];exact track
  have pack:Chrono.Trail.Narrow A.main q s.offset:=by rw [m];exact physical
  obtain ⟨B,path,fr,ax,ok,live,wire⟩:=Chrono.Tint.Entry.chain_run (codec:=C) (I:=I) (σ:=σ)
    ready tail list base' wk use cash pack bound len
  rw [m] at fr
  exact ⟨B,_,step.andThen path,by omega,fr,ax.trans aux,ok,live,wire⟩

#print axioms runFinish
end WordAudit.Schur
