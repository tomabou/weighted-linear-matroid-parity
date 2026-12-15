import WordAuditEnumerate
import WordAuditPairRead
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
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



open WordRelative.Source (Reach)
open Pairs (Realized)
open Pairs.Build (Aim)
open Chrono (tracks)
open Chrono.Tint (number)
open Chrono.Tint.Entry (Wired)
open BoardCalendar
open Sweeper (Pass)
variable {a₀:Ready sc job.u x}

theorem rows {s z:Frontline F P} {w:Books P}
    (p:Pass sc u w s xs z):z.desk.shelf.rows=s.desk.shelf.rows:=by
  induction p with
  | stop=>rfl
  | more v _ ih=>rw [ih];cases v <;>rfl

theorem actualKey (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (key:t.key=some (k,δ)) (r:Realized sc u x k t) :
    (Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) ∧
    (∃l f g q,l.desk=x.pre.line.desk ∧ RoundState.Trigger r.pre.state δ ∧
      RoundState.Release r.pre.state l δ f g k q ∧ y.line=q.result.front):=by
  rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,tied,_⟩
  · contradiction
  cases Option.some.inj key
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    have doubled:=Option.some.inj (cap.symm.trans tied)
    have cancel (a b:ParityPrice.Lex P) (h:a+a=b+b):a=b:=by grind
    cases cancel _ _ doubled
    exact ⟨trail,_,_,_,_,same,evt,old,rfl⟩
  | _=>contradiction
#print axioms actualKey
end Foreign.Weave
end WordAudit
