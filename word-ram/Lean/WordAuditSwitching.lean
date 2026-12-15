import WordAuditEntry
import WordAuditIntake
import WordAuditFolio
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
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



def GateIndex (h:Mem b) (x:Sheet F P):=
  ∀d,x.line.desk.s.g.role d=.plus→
     WordRAM.get h .gram 8 19 (x.line.desk.s.g.block d+1)=x.line.desk.s.entry d

theorem switching (e:Intake h N x name) (lim:∀i∈axes x,i<N) (small:Small b N)
    (blocks:∀i∈axes x,WordRAM.get h .gram 8 0 i=x.line.desk.s.g.block i+1) (gates:GateIndex h x)
    (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (key:t.key=some (k,δ)) :
    Switch.Evidence h k (name (Notify.entry x k)) := by
  have enter:Notify.entry x k∈axes x:=(live_at paid issue mj key).2
  have facts:k∈x.book.cs ∧ x.line.desk.s.g.role (x.book.stalk k)=.plus ∧
      Notify.entry x k=x.line.desk.s.entry (x.book.stalk k):=by
    rcases issue.origin with ⟨rfl,_⟩|⟨p,d,rfl,_,won,_,mask⟩
    · exact False.elim (List.not_mem_nil mj)
    cases Option.some.inj key
    cases paid.event with
    | release closed trail clean same names evt cap old fee =>
      have sites:=Doorway.sites old evt same
      have eq:=Option.some.inj (old.selected.symm.trans won)
      subst k
      have plus:=((a.before closed).state.mounted.st.flag sites.mem sites.pay).2
      have same₁:x.pre.line.desk.s=x.line.desk.s:=trail.structural.1
      refine ⟨sites.mem,?_,?_⟩
      · rw [←same₁]
        exact plus
      unfold Notify.entry
      rw [same₁]
    | _ => contradiction
  obtain ⟨mk,plus,same⟩:=facts
  have each (i:Nat) (flag:i=(x.book.link k).1 ∨ i=(x.book.link k).2) : i∈axes x:=by
    apply a.state.mounted.st.rowOrder.mem_iff.mpr
    apply List.mem_append_right
    apply ParityTight.ends_iff.mpr
    exact ⟨x.book.link k,List.mem_map_of_mem mk,flag⟩
  have left:=each _ (.inl rfl)
  have right:=each _ (.inr rfl)
  have small₁:=lim _ left
  have small₂:=lim _ right
  have live:x.book.stalk k∈axes x:=by unfold Books.stalk;split <;> assumption
  refine ⟨_,_,x.line.desk.s.g.block (x.book.stalk k)+1,Notify.entry x k,small.down small₁,
    small.down small₂,?_,?_,?_,(gates _ plus).trans (congrArg Nat.cast same.symm),(e.view _ enter).fwd⟩
  · simpa [Ingest.dir] using e.index.first _ mk
  · simpa [Ingest.dir] using e.index.last _ mk
  have bit₁:=e.index.bits k mk _ small₁
  unfold Ingest.dir Ingest.bit at bit₁
  have get₁:=blocks _ live
  rw [bit₁]
  unfold Books.stalk at get₁ ⊢
  cases val:x.book.sets k (x.book.link k).1 <;> simpa [val] using get₁

#print axioms switching
end Foreign.Weave
end WordAudit
