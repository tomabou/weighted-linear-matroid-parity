import WordClockGapScan
import WordClockGapRepoint
import WordFieldCapFlag
import WordHighQuotes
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}


namespace Gap
open Cuts (bank gap mask dir)
variable {up:Bool} {rx tx:List Nat}

open WordClockMin (role first pair cutoff bid)
variable {r₂ r₃:Nat}

open WordAudit.Foreign.Weave
variable {s t:Slots}

variable {resultBit:Bool}

variable {postPtr:Nat→Nat}

variable {J₁ J₂:Nat→Nat}

open WordRAM.Native.Virtual
open WordRAM.Native.Virtual.Feed (Quoted rows plus)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
variable {A:Feed.Map} {L₀ R₀:Nat→Nat} {H₀:File b}

theorem quotedPass
    (L:Lines b pc (code pc lane up) prog) (atPc:σ.pc.val=pc)
    (bids:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x σ mapping (rows p N) (vector V L₀ R₀) (prices M L₀ R₀))
    (mem:Loaded σ D₀ N p) (ids:∀i∈(task x).xs,A.name i<N)
    (uniq:∀i∈(task x).xs,∀j∈(task x).xs,A.name i=A.name j→i=j)
    (zero:index σ 2=0) (pos:index σ 17=plus p N)
    (start:index σ 8=base+2)
    (stop:index σ 9=loc base (current x true sideBit).length+2)
    (bottom:index σ 11=line)
    (cursor:index σ 10=loc line (current x lane (!sideBit)).length)
    (sMin:16<base) (rMin:16<line)
    (sMax:loc base (current x true sideBit).length≤D₀+57*N)
    (rMax:loc line (current x lane (!sideBit)).length≤D₀+57*N)
    (send:Cycle.Array σ base (current x true sideBit) x.line.desk.s.g.block J₁ (pointer D₀ N A.name))
    (recv:Cycle.Array σ line (current x lane (!sideBit)) x.line.desk.s.g.block J₂ (pointer D₀ N A.name))
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (D₀+101*N))
    (sm:Small b (n+fee r w (2*(task x).xs.length))):
    ∃Y τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      q≤fee r w (2*(task x).xs.length) ∧ τ.pc.val=pc+27 ∧
      (∀i∈current x true sideBit,index τ (cache D₀ N A.name i+offset lane up)=
          loc line (gap x i lane (!sideBit) up)) ∧
      (∀j,Small b j→cold (current x true sideBit) (cache D₀ N A.name) lane up j→
        index τ j=index σ j) ∧ Scratch.Clean H Y ∧ Arena.Low τ (n+q) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  have z:=book.equipped lane (!sideBit)
  have eq:Equipped x lane (!sideBit) H (aliasOf p A.name) mapping (rows p N) r w (grand u) K
      (vector V L₀ R₀) (prices M L₀ R₀) sc:=
    ⟨live.table,z.stored,z.order,z.covers,z.size,z.room⟩
  have a:Position σ x sc u A.name D₀ N p base line lane sideBit
      (vector V L₀ R₀) (prices M L₀ R₀) mapping (rows p N) J₁ J₂:=by
    refine ⟨mem,ids,zero,by rw [pos];exact book.focus,by rw [pos];exact book.origin,?_,?_,
      fun i h=>book.sender i h lane,start,stop,bottom,cursor,sMin,rMin,sMax,rMax,send,recv⟩
    · intro h
      unfold WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt at key
      split at key
      · assumption
      have:=key.1;omega
    intro h
    unfold WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt at key
    split at key
    · omega
    exact key.2.2
  exact scan L atPc bids a eq uniq lo lit cap sm

#print axioms quotedPass
end Gap
end Clock.Agenda
end WordAudit
