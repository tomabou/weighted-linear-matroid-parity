import WordAuditCampus
import WordAuditPopStep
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






theorem Campus.grab (e:Campus job C ctrl tab X z buf k n σ H)
    (placed:arena tab job+64*job.N≤X.ix (header tab+1))
    (span:Small b (arena tab job+64*job.N))
    (fixed:Pop.Fixed σ τ) (child:index τ 17=j) (lim:j≤n) (aux:Y.aux=H.aux) :
    Campus job C ctrl tab X z buf k n τ Y ∧ Archive σ τ (arena tab job) job.N:=by
  have ark:Archive σ τ (arena tab job) job.N:=fun i si lo _ _=>fixed.untouched i si (by omega)
  have low:=(scale_ok job).1
  refine ⟨e.regain ark ⟨?_,fixed.data.trans e.shown.data,fixed.out.trans e.shown.out,?_⟩
    ?_ ?_ (aux.symm ▸ e.table) span,ark⟩
  · intro i si pin
    have neq:i≠17:=by
      have:=StencilQuiet.low tab
      unfold WordRAM.FieldCPU.Arena.pinned at pin
      omega
    exact (fixed.untouched i si neq).trans (e.shown.keep i si pin)
  · intro i si
    by_cases eq:i=17
    · subst i;omega
    exact Nat.le_trans (Nat.le_of_eq (fixed.untouched i si eq)) (e.shown.low i si)
  · refine Vault.keep e.park ?_ ?_
    · obtain ⟨ρ,t,_⟩:=e.park.2.2.2.2
      exact t.shape.prepare.hi.down (by have:=e.park.2.1;omega)
    intro i si lo _ _
    exact fixed.untouched i si (by have:=e.park.1;omega)
  intro i left right
  exact (fixed.untouched i (span.down (by omega)) (by omega)).trans (e.live i left right)

theorem child_member (issue:Issued u x bill D E t) (key:t.key=some (k,δ)) (mj:j∈t.children):
    j∈x.book.cs:=by
  rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_⟩
  · contradiction
  cases Option.some.inj key
  exact List.mem_reverse.mp (List.mem_filter.mp mj).1

#print axioms Campus.grab
#print axioms child_member
end Foreign.Weave
end WordAudit
