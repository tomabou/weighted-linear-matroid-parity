import WordAuditQueue
import WordAuditSwitching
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





def Held (h:Mem b) (cs:List Nat):=
  WordRAM.get h .gram 5 0 9=cs.length ∧ ∀i<cs.length,WordRAM.get h .gram 14 2 i=Flat.atAxis cs i

theorem Intake.tabs (e:Intake h N x name) (a:Ready sc u x) (lim:∀i∈axes x,i<N)
    (keys:Held h x.book.cs):Nest.Tabs h N x.book:=by
  refine ⟨e.index,?_,keys.1,?_⟩
  · intro j mj
    have each (i:Nat) (flag:i=(x.book.link j).1 ∨ i=(x.book.link j).2):i<N:=by
      apply lim
      apply a.state.mounted.st.rowOrder.mem_iff.mpr
      apply List.mem_append_right
      apply ParityTight.ends_iff.mpr
      exact ⟨x.book.link j,List.mem_map_of_mem mj,flag⟩
    exact ⟨each _ (.inl rfl),each _ (.inr rfl)⟩
  intro i j val
  rw [keys.2 i (List.getElem?_eq_some_iff.mp val).choose,Flat.atAxis,val,Option.getD_some]

theorem Intake.persistent (e:Intake h N x name) (v:Nest.Tabs h N x.book)
    (sm:Small b 66) (frame:Nest.Kept h mem) : Intake mem N x name:=by
  refine ⟨(v.transport sm frame).all,?_,?_,?_⟩
  · intro i lt
    exact (frame.block 8 (sm.down (by decide)) 3 (sm.down (by decide))
      (by unfold Nest.safe;decide) i).trans (e.active i lt)
  · intro i mi
    have p:=e.view _ mi
    exact ⟨(frame.block 8 (sm.down (by decide)) 12 (sm.down (by decide))
        (by unfold Nest.safe;decide) _).trans p.inv,
      (frame.block 8 (sm.down (by decide)) 13 (sm.down (by decide))
        (by unfold Nest.safe;decide) _).trans p.fwd,
      (frame.block 8 (sm.down (by decide)) 14 (sm.down (by decide))
        (by unfold Nest.safe;decide) _).trans p.row⟩
  intro j mj i mi
  exact (frame.block 15 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) _).trans
    (e.route j mj i mi)

theorem listNative (L:Lines b pc (Nest.queue src) prog) (atPc:σ.pc.val=pc)
    (space:Small b 66) (span:index σ src=N) (parent:index σ 14=k)
    (e:Intake H.main N x name) (lim:∀i∈axes x,i<N) (keys:Held H.main x.book.cs)
    (blocks:∀i∈axes x,WordRAM.get H.main .gram 8 0 i=x.line.desk.s.g.block i+1)
    (gates:GateIndex H.main x)
    (paid:Debit a D y E bill) (issue:Issued u x bill D E t) (key:t.key=some (k,δ)) :
    ∃Y q,Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+5),Y⟩) q ∧
      Nest.Kept H.main Y.main ∧ Y.aux=H.aux ∧
      Nest.Output Y.main t.children.reverse ∧
      Intake Y.main N x name ∧ Held Y.main x.book.cs ∧
      (∀i∈axes x,WordRAM.get Y.main .gram 8 0 i=x.line.desk.s.g.block i+1) ∧
      GateIndex Y.main x ∧
      q≤9+Nest.budget N x.book.cs.length t.children.length:=by
  have tab:=e.tabs a lim keys
  have data:k∈x.book.cs ∧ t.children=x.book.cs.reverse.filter (asks x.book k):=by
    rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_⟩
    · contradiction
    cases Option.some.inj key
    refine ⟨?_,rfl⟩
    cases paid.event with
    | release _ _ _ _ _ _ _ old _ =>
      have eq:=Option.some.inj (old.selected.symm.trans won)
      rw [←eq]
      exact old.mature.1
    | _=>contradiction
  have docket:=Slice.docket a.state.mounted.st a.state.mounted.stock.cab
  obtain ⟨Y,q,run,frame,aux,out,fee⟩:=Nest.assemble (C:=C) (I:=I) L atPc tab docket data.1 space span parent
  rw [data.2]
  refine ⟨_,_,run,frame,aux,out,e.persistent tab space frame,⟨(tab.transport space frame).count,?_⟩,
    ?_,?_,fee⟩
  · intro i lt
    exact (frame.block 14 (space.down (by decide)) 2 (space.down (by decide)) (.inl (by decide)) _).trans
      (keys.2 i lt)
  · intro i mi
    exact (frame.block 8 (space.down (by decide)) 0 small_zero (by unfold Nest.safe;decide) _).trans
      (blocks i mi)
  intro d plus
  exact (frame.block 8 (space.down (by decide)) 19 (space.down (by decide)) (by unfold Nest.safe;decide) _).trans
    (gates d plus)

#print axioms listNative
end Foreign.Weave
end WordAudit
