import WordAuditPairRepack
import WordAuditPairNarrow
namespace WordAudit.Pairs.Reply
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

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

open RollCode (Tape pack setI)
open WordRAM.FieldCPU (Start state)
open StencilPort (header)
open StencilRelink (Buffer)
open PortChart.Exit.Doorway.Resident (Panel Peeled)
variable {X Z:Tape F} {ctrl:Ctrl F P} {tab:TensorBlocks.Table} {W ptr ret:Nat}
    {T:FiveStore.Store F} {rows cols:List Nat}


theorem native (L:Lines b pc (code pc) prog)
    (c:Const S.env) (a:Aim S.main x.pre.line name N)
    (r:Realized sc u x k t) (panel:Panel Q x.pre.line.desk.shelf rows cols)
    (half:Half M S.main N x.pre.line name Q g)
    (v:Peeled tab T N W ptr p name Q rows Z X) (lo:28<p)
    (high:28<X.ix (header tab+1))
    (pre:Start prog u (pack ctrl X ret) n) (size:Small b n) (base:pc+7≤n):
    ∃Y,Run C I prog (state C S (pack ctrl X pc))
        (.step (state C Y (pack ctrl (consumed X) (pc+7)))) (265*rows.length+1) ∧
      Start prog u (pack ctrl (consumed X) (pc+7)) n ∧ Buffer tab T N W ptr (consumed X) ∧
      Const Y.env ∧ Y.aux=S.aux ∧ Residue S.main Y.main x.pre.line Q ∧
      Chrono.Trail.Narrow Y.main Q g:=by
  have small (i:Nat):Small b (X.ix i):=size.down (pre.moves.2 _)
  obtain ⟨ps,perm,q⟩:=queue C ctrl pc small v lo
  have len:=perm.length_eq.trans (List.length_map _)
  have ok:=legal Q panel (Doorway.Resident.clipped r.sites.door r.sites.lay rfl rfl rfl panel) perm
  obtain ⟨τ,Y,path,frame,stop,ready,aux,h,d⟩:=scan (C:=C) (I:=I) L c a q ok
  refine ⟨Y,?_,remaining pre base,protectedBuf v.buffer high,ready,aux,h,narrow r panel perm d h half c.space⟩
  unfold atPC at path
  rw [len,repack frame stop (c.space.down (by decide))] at path
  exact path

#print axioms native
end WordAudit.Pairs.Reply
