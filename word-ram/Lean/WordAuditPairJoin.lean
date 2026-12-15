import WordAuditPairSplice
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
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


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
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t

theorem joined (r:Realized sc u x k tx) (a:Aim A X₀ name nn)
    (low:2≤nn) (c:Const H.env) (dst:index σ 26=idx) (last:index σ 19=nn)
    (half:Half A H.main nn X₀ name Q l.offset) (fr:Frame A H.main)
    (vis:Present A nn X₀ x.book k name) (old:tracks A 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)
    (space:Small b (n+amt)) (fit:cut≤n)
    (pre:Start image₀ u (pack ctrl U (front.length+24)) n):
    ∃(Y:File b) (Z:Tape F) (fee j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (pack ctrl Z cut))) fee ∧
      fee≤615*nn+8+amt ∧ j≤amt ∧
      Start image₀ u (pack ctrl Z cut) (n+j) ∧ Buffer t S nn W D Z ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→Z.ix i=index σ i) ∧
      (∀i,3≤i→Z.mem i=U.mem i) ∧ Const Y.env ∧ Y.aux=H.aux ∧
      Present Y.main nn X₀ x.book k name ∧
      tracks Y.main 0 nn (mixed Q l.offset X₀) ∧
      Reply.Residue H.main Y.main X₀ Q ∧ Entered Y.main Q l.offset ∧
      25<Z.ix (Tab+1):=by
  rw [splice] at pre
  rw [prelude_length] at fit
  rw [splice,prelude_length]
  obtain ⟨Y,Z,fee,j,read,cost,count,start',buffer,fixed,field,lit,aux,res,done⟩:=
    Reply.appliedPlus (weights:=weights) r (a.shift fr) low c dst last half
      le pos high shown buf cap model size hp ceil space fit pre
  have amt₀:U.ix (Tab+1)≤n:=pre.moves.2 _
  have floor:49≤Tab:=by unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have sm:Small b (Tab+1):=space.down (by omega)
  refine ⟨Y,Z,fee,j,read,cost,count,start',buffer,fixed,field,lit,aux,
    vis.shift a r fr half res,Reply.mixed_read c.space old half res,res,done,?_⟩
  rw [fixed _ sm (by omega) (by omega),shown.keep _ sm (by unfold pinned;omega)]
  omega

#print axioms joined
end WordAudit.Schur
