import WordAuditPairFinish
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


variable {s : Log F P} {B : RebuildLive.State F (ParityPrice.Lex P)} {mk : k∈B.w.keys}
  {δ : ParityPrice.Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)


open Flat.Freeze (passage setReg)
open Probe (Lines)
variable {pc:Nat} {T₀:File b}

variable {t' d':Nat} {oldBook:Book P}
local notation "Z" => (Log.shade (s.openArm B k mk δ q₀ pool r p xs) cells)


theorem chain_args (a:Primed file.env N (bud B.w k) e r p)
    (L:Lines b pc applyPair prog) (m:tracks file.main 0 N f)
    (live:Relay.Live file.main N s.desk.s) (old:Wired file.main s.desk.s)
    (covered:∀i,s.desk.s.g.role i=.plus→Seen f N (s.desk.s.g.block i+1))
    (c:Station.Cascade s B k g₀ r mk sc δ q₀ pool e p xs cells Gph t' d' oldBook)
    (physical:Trail.Narrow file.main q₀ s.offset) (bound:bud B.w k<N) (len:q₀.units.length≤N):
    ∃Y,passage codec I σ prog pc 0 5 file Y (891*N+105) ∧
      Delta file.main Y.main ∧ Y.aux=file.aux ∧ Trail.Args Y.env N e r p ∧
      Relay.Live Y.main N (Z).desk.s ∧ Wired Y.main (Z).desk.s:=by
  obtain ⟨Y,run,f,eq,ready,table,prev⟩:=advancePrev (codec:=codec) (σ:=σ) (I:=I) a L m live covered
  have room:=spaceOf (cells:=cells) c.thread c.paid c.layout physical live.room
  have sm:Small b (pc+5):=L.cap
  have pos:(go σ (pc+4)).pc.val=pc+4:=idx_eq (sm.down (by omega))
  have step:Native.fetch prog (go σ (pc+4))=.execute false path:=by
    rw [Native.fetch,pos,L.line 4 (show 4<5 by decide)];rfl
  have wired:Wired Y.main s.desk.s:=by
    intro i mi
    exact (f.gr 8 (a.space.down (by decide)) 19 (a.space.down (by decide)) (by decide) _).trans (old _ mi)
  obtain ⟨h,op,fr,res,v⟩:=narrow (cells:=cells) (codec:=codec) (I:=I) c.thread c.paid c.layout
    c.seq ready (together physical a.toConst f) table wired prev bound len room step
  rw [Ordinary.next,pos,Nat.add_assoc pc 4 1] at op
  have shift:Delta file.main Y.main:=
    ⟨fun _ sx _ sy ne=>f.gr _ sx _ sy (by omega),f.other⟩
  rw [show 891*N+105=14+149*N+(742*N+91) by omega]
  exact ⟨{Y with main:=h},run.append op,shift.trans fr,eq,ready,res,v⟩

#print axioms chain_args
end Entry
end Tint
end WordRAM.Native.Low32.Chrono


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



theorem finishArgs {head:Nat} (L:Lines b pc (finish head) prog)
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
      Chrono.Tint.Entry.Delta H.main Y.main ∧ Y.aux=H.aux ∧ Chrono.Trail.Args Y.env N e p₀ p ∧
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
  obtain ⟨B,path,fr,ax,ok,live,wire⟩:=Chrono.Tint.Entry.chain_args (codec:=C) (I:=I) (σ:=σ)
    ready tail list base' wk use cash pack bound len
  rw [m] at fr
  exact ⟨B,_,step.andThen path,by omega,fr,ax.trans aux,ok,live,wire⟩

#print axioms finishArgs
end WordAudit.Schur

