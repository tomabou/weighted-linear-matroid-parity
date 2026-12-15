import WordAuditLanePublish
namespace WordAudit.Pairs.Lane
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Native.Low32 Lean.Grind
open WordWide (lit)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (Lines index)
open PeelArray (Block)
set_option maxHeartbeats 960000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc v p i j k N q r z y:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {H Y:File b} {prog:List Code}
  {a d:Expr} {m n:Int} {xs:List Nat}

open ParityCode ForestLine.Executable BoardWalk
open PortChart.Exit.Doorway.Resident (Panel)
open WordRAM.FieldCPU (Start)
open WordRAM.FieldCPU.Arena (Shown liftTape pinned)
open StencilPort (header)
open RollCode (Tape pack)
open StencilRelink (Buffer)
variable {P:Type} {s:Frontline F P} {name:Nat→Nat} {Q₀:Tiles}
    {X:Tape F} {ctrl:Ctrl F P} {tab:TensorBlocks.Table}
    {D n₀ W:Nat} {S:FiveStore.Store F} {u:Input F P}
    {ys:List Nat}

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] 
open WordRAM.FieldCPU.Arena (unpack)
open WordRAM.FieldCPU (state)


open PortChart.Exit PortChart.Exit.Station
open PortChart.Exit.RoundState.Rotor
open WordRAM.FieldCPU (env)
open Doorway.Resident (quotation native Peeled)
open PortBill (physical)
variable {front back:List Code} {ret top:Nat} {sc:Scalars P} {x:Sheet F P}
  {pre₀:Ready sc u x.pre} {weights:Ix b→Word b}
local notation "TQ" => (qtile u x k)
local notation "N₀" => physical u.n

def scanned (front:List Code):=front++scan front.length

theorem width (front:List Code):(scanned front).length=front.length+24:=by
  rw [scanned,List.length_append];rfl

theorem gate (front back:List Code) (tab:TensorBlocks.Table) (ret:Nat)
    (s:Small b (front.length+24)):
    Lines b front.length (scan front.length) (WordRAM.FieldCPU.Mating.link (scanned front) tab ret back):=by
  refine ⟨s,?_⟩
  intro i hi
  unfold WordRAM.FieldCPU.Mating.link
  rw [List.append_assoc (scanned front)]
  exact WordBootCell.embedded _ _ _ i hi

local notation "prog₀" => WordRAM.FieldCPU.Mating.link (scanned front) tab ret back
theorem peeled (s:Doorway.Sites pre₀.state k) (low:2≤N₀)
    (c:Const H.env) (dst:index σ 26=p) (last:index σ 19=N₀)
    (flags:Flags H.main N₀ x.pre.line name (visible (TQ)))
    (decode:∀i∈x.pre.line.desk.shelf.axes,Chrono.Decode.Data H.main x.pre.line name i)
    (le:header tab≤D) (place:p=D+60*N₀) (high:p+2*N₀≤X.ix (header tab+1))
    (shown:Shown C ctrl tab N₀ D X σ n₀) (buf:Buffer tab S N₀ W D X)
    (cap:N₀≤64*W*W) (model:WordField.Model x.pre.line name top S)
    (size:x.pre.line.desk.shelf.axes.length≤32*u.n) (pos:0<u.n) (ceil:top≤N₀)
    (room:Small b (front.length+24))
    (space:Small b (n₀+quotation tab N₀ W (TQ).units.length))
    (pre:Start (prog₀) u (pack ctrl X (front.length+24)) n₀) :
    ∃(τ:State b f) (Y:File b) (Z:Tape F) (q j:Nat) (R K:List Nat),
      Run C (env C u weights) (prog₀) (atPC σ H front.length)
        (.step (state C Y (pack ctrl Z ret))) q ∧
      q≤350*N₀+7+quotation tab N₀ W (TQ).units.length ∧
      j≤quotation tab N₀ W (TQ).units.length ∧
      Start (prog₀) u (pack ctrl Z ((scanned front).length+PeelMachine.size tab PeelSolve.cmd)) (n₀+j) ∧
      Panel (TQ) x.pre.line.desk.shelf R K ∧
      Peeled tab S N₀ W D p name (TQ) R (liftTape X τ) Z ∧
      (∀i,Small b i→header tab≤i→(i<p ∨ p+2*N₀≤i)→Z.ix i=index σ i) ∧
      Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  have live (i:Nat) (mi:i∈(TQ).ports):i∈x.pre.line.desk.shelf.axes:=
    pre₀.state.mounted.st.rowOrder.mem_iff.mpr (s.door.reach i (Tiles.listed.mp mi).1).1
  obtain ⟨τ,Y,q,R,K,path,cost,panel,input,ready,buffer,kept,cn,main,aux⟩:=
    publish (I:=env C u weights) (gate front back tab ret room) c dst last flags live
      (fun _ mi=>Nat.lt_of_lt_of_le (model.lt _ mi) ceil) decode le place low high
      shown buf (space.down (by omega)) pre
  have addr:=width front
  rw [←addr] at ready path
  obtain ⟨Z,j,price,after,run,result⟩:=native C Y weights (scanned front) back ret buffer cap
    input s.door s.lay rfl rfl rfl panel model size pos ceil ready space
  change j≤quotation tab N₀ W (TQ).units.length at price
  have cp:q+(j+1)≤350*N₀+7+quotation tab N₀ W (TQ).units.length:=by omega
  refine ⟨τ,Y,Z,_,_,_,_,path.append run,cp,price,after,panel,result,?_,cn,main,aux⟩
  intro i si hi out
  rw [result.fixed i hi out,show (liftTape X τ).ix i=index τ i from ite_eq_left si]
  have:=StencilQuiet.low tab
  exact kept _ si (by omega) (.inr (by omega)) (by omega)

#print axioms peeled
end WordAudit.Pairs.Lane
