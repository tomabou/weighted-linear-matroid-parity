import WordAuditSingle
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
open WordRAM.FieldCPU.Gauss (arena high)
open StencilPort (header)
open PortChart (Job)
variable {R B A resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}




open PortEpoch.Physical.Sparse (bitReal)

open WordAudit.Sensor (Control Progress)
variable {h:Mem b} {t:WordAudit.Tick F P} {bill:Bill}

open WordRAM.Native.Low32
open WordRAM.Native.Low32.Flat hiding axes
open WordRAM.Native.Low32.Flat.Freeze (passage)






variable {popAt:Nat}

theorem trip {a0:Ready sc job.u x}
    (w:Wiring recipe b prog out pc start pos popAt done)
    (c:Setup recipe.tab job b X S B W sc z x buf name D top)
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill)
    (issue:Issued job.u x bill D E t) (key:t.key=some (k,δ)) (sub:xs⊆t.children)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n) (atPc:σ.pc.val=popAt)
    (e:Campus job C ctrl recipe.tab X z buf k n σ H) (s:Surface H.main job.N x name)
    (stack:Nest.Output H.main xs.reverse) (room:Small b (n+xs.length*gained job+1))

    (tail:∀ (υ:State b f) (Y:File b),υ.pc.val=done→
      Campus job C ctrl recipe.tab X z buf k (n+xs.length*gained job) υ Y→
      Archive σ υ (arena recipe.tab job) job.N→
      Reply H.main Y.main job.u x k t name xs→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads
      (xs.length*tariff job+(75+host)):=by
  induction xs generalizing σ H n with
  | nil =>
    obtain ⟨left,_⟩:=Notify.segments w.side
    obtain ⟨Y,path,main,aux⟩:=Nest.drained (C:=C) (I:=env C job.u weights) left atPc w.space stack
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at tail ⊢
    refine .host path (tail _ _ (idx_eq w.doneAt) (e.going _ aux) ?_ ?_)
    · exact fun _ _ _ _ _=>rfl
    rw [main]
    exact Reply.nil
  | cons j xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at room tail ⊢
    have mj:j∈t.children:=sub (by simp)
    have small:Small b j:=by
      have:=c.ids _ (child_member issue key mj)
      have lim:=(c.space pre (room.down (by omega))).2
      exact room.down (by omega)
    rw [Nat.add_comm (xs.length*tariff job),Nat.add_assoc]
    refine single w c track paid issue key mj pre atPc e s stack (room.down (by omega)) ?_
    intro τ A pos step ark first rest
    have pre':Start prog job.u (pack ctrl X (pc+2)) (n+gained job):=
      ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
        (by omega)⟩,Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),
        Nat.le_trans pre.pairs (by omega),Nat.le_trans pre.columns (by omega)⟩
    refine ih (fun _ h=>sub (List.mem_cons_of_mem _ h)) pre' pos step
      (s.keep a0 c.lim first.toKept w.space) rest (room.down (by omega)) ?_
    intro υ Y atEnd e' ark' latter
    rw [show n+gained job+xs.length*gained job=n+(xs.length*gained job+gained job) by omega] at e'
    exact tail _ _ atEnd e' (ark.trans ark') (first.cons latter small)

#print axioms trip
end Foreign.Weave
end WordAudit
