import WordAuditPairReplies
import WordAuditPairChild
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

open ParityNonzero (Only)
open WordAudit.Pairs.Build (physical)
theorem legal (q:Tiles) (a:Panel q s.desk.shelf rows cols)
    (w:Only s.desk.shelf.M rows cols q.mate)
    (perm:ps.Perm (rows.map (fun i=>(name i,name (q.mate i))))):Legal ps name s q:=by
  intro p mem
  obtain ⟨i,m,rfl⟩:=List.mem_map.mp (perm.mem_iff.mp mem)
  obtain ⟨mc,inv,_⟩:=w.1.row _ m
  exact ⟨i,List.mem_append.mpr (.inl (a.row m)),q.mate i,List.mem_append.mpr (.inr (a.col mc)),
      rfl,rfl,inv⟩

theorem match_all (q:Tiles) (a:Panel q s.desk.shelf rows cols)
    (w:Only s.desk.shelf.M rows cols q.mate)
    (perm:ps.Perm (rows.map (fun i=>(name i,name (q.mate i))))) (d:Done ps name s q h)
    (i:Nat) (mi:i∈q.ports) (ng:i≠q.g):get h .gram 8 10 i=q.mate i:=by
  have m:=(a.exact i).mpr ⟨mi,ng⟩
  rcases List.mem_append.mp m with r|c
  · exact d (name i,name (q.mate i)) (perm.mem_iff.mpr (List.mem_map_of_mem r))
      i (List.mem_append.mpr (.inl (a.row r))) (.inl rfl)
  obtain ⟨r,inv⟩:=w.1.col _ c
  exact d (name (q.mate i),name (q.mate (q.mate i))) (perm.mem_iff.mpr (List.mem_map_of_mem r))
    i (List.mem_append.mpr (.inr (a.col c))) (.inr (congrArg name inv.symm))

theorem narrow (r:Realized sc u x k t) (a:Panel Q x.pre.line.desk.shelf rows cols)
    (perm:ps.Perm (rows.map (fun i=>(name i,name ((Q).mate i))))) (d:Done ps name x.pre.line Q h)
    (fr:Residue a' h x.pre.line Q) (half:Half M a' N x.pre.line name Q g)
    (sm:Small b 66):Chrono.Trail.Narrow h Q g:=by
  refine ⟨?_,?_,?_⟩
  · intro i m e
    rw [fr.cells 8 (sm.down (by decide)) 0 small_zero (by decide) i]
    exact half.key _ m e
  · intro i m e
    rw [fr.cells 8 (sm.down (by decide)) 9 (sm.down (by decide)) (by decide) i]
    exact half.pair _ m e
  intro i mi _ ng
  exact match_all Q a (Doorway.Resident.clipped r.sites.door r.sites.lay rfl rfl rfl a)
    perm d _ mi ng

#print axioms narrow
end WordAudit.Pairs.Reply
