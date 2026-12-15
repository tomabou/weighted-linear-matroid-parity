import WordAuditLaneInput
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

theorem publish (L:Lines b pc (scan pc) prog)
    (c:Const H.env) (dst:index σ 26=p) (last:index σ 19=N)
    (flags:Flags H.main N s name (visible Q₀))
    (live:∀i∈Q₀.ports,i∈s.desk.shelf.axes)
    (capacity:∀i∈s.desk.shelf.axes,name i<N)
    (decode:∀i∈s.desk.shelf.axes,Chrono.Decode.Data H.main s name i)
    (le:header tab≤D) (place:p=D+60*N) (big:2≤N)
    (high:p+2*N≤X.ix (header tab+1))
    (shown:Shown C ctrl tab N D X σ n₀)
    (buf:Buffer tab S N W D X) (space:Small b n₀)
    (pre:Start prog u (pack ctrl X (pc+24)) n₀):
    ∃τ:State b f,∃Y q R K,Run C I prog (atPC σ H pc)
        (.step (state C Y (pack ctrl (liftTape X τ) (pc+24)))) q ∧ q≤350*N+6 ∧
      Panel Q₀ s.desk.shelf R K ∧
      PortPeelABI.Input tab N D p (R.map name) (K.map name) (liftTape X τ) ∧
      Start prog u (pack ctrl (liftTape X τ) (pc+24)) n₀ ∧ Buffer tab S N W D (liftTape X τ) ∧
      (∀i,Small b i→i≠11→(i<24 ∨ 26<i)→(i<p ∨ p+N≤i)→index τ i=index σ i) ∧
      Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  obtain ⟨R,K,panel,rows,cols,len⟩:=ordering flags live capacity decode
  have bound:(pick H.main N 1).length+(pick H.main N 2).length≤N:=by
    rw [←rows,←cols,List.length_map,List.length_map,←List.length_append];exact len
  have low:=StencilQuiet.low tab
  have amt:X.ix (header tab+1)≤n₀:=pre.moves.2 _
  obtain ⟨τ,Y,q,path,fee,e,cn,main,aux⟩:=scanRun (C:=C) (I:=I) L c (by omega)
    (space.down (by omega)) dst last (proper flags) bound
  have tags:∀i∈pick H.main N 1++pick H.main N 2,i<N:=by
    intro i mi
    exact (List.mem_append.mp mi).elim (fun h=>(picked.mp h).1) (fun h=>(picked.mp h).1)
  obtain ⟨input,view⟩:=e.input bound tags low le place big high shown amt space
  have view':Shown C ctrl tab N D X (go τ (pc+24)) n₀:=⟨view.keep,view.data,view.out,view.low⟩
  have cap:Small b (pc+24):=L.cap
  obtain ⟨machine,start,buffer⟩:=unpack view' (idx_eq cap) pre buf
  refine ⟨τ,Y,q,R,K,?_,fee,panel,?_,start,buffer,?_,cn,main,aux⟩
  · unfold state
    rw [show Ordinary.lower b C (pack ctrl (liftTape X τ) (pc+24))=go τ (pc+24) from machine]
    exact path
  · rw [rows,cols]
    exact input
  intro i si n1 region out
  exact e.keep i si n1 region (by omega)

#print axioms publish
end WordAudit.Pairs.Lane
