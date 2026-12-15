import WordClockCapPivot
import WordClockTicket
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

namespace Clock.Cap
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


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}



variable {X Y:ParityPrice.Lex P}


variable {amount:Nat→ParityPrice.Lex P}


open WordClockMin (falling stable)




open WordRelative WordRelative.Signed WordRelative.Source WordOrbit
open WordRAM.FieldCPU.Fine (meter alarm)
open WordAudit.Clock.Agenda (sortCharge)

def remainder (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  let d:=FiveScanFast.height t
  let n:=t.xs.length
  let s:=(FiveScan.run t).misses.length
  4*sortCharge r w d n +
  4*n*(5+d*(274+2427*r+209*w)) +
  (WordClockTrace.contests t).length*(268+2427*r+209*w) +
  (164+31*(6*n+12)) +
  11*(2*n+s) +
  48*(4*10*n+8*(6*n+3)+4*3*n) +
  240*n+256*(s+FiveIndexCost.counter t)

theorem pay (a:Ready sc u x) (legal:u.Legal) (r w:Nat) :
    (8+x.book.cs.length*(268+2427*r+209*w)+6*x.book.cs.length) + remainder x r w ≤ meter x r w := by
  have sz:=RoundState.countAxes a.state.mounted.st a.state.even
  change (task x).xs.length=2*(grand u+x.book.cs.length) at sz
  have pos:=(WordAudit.sizes legal).1
  unfold remainder meter
  dsimp only
  rw [Nat.add_mul x.book.cs.length]
  omega

variable {tr:Bill} {tab:TensorBlocks.Table}

theorem funded (h:Enabled tab sc u x) (step:Debit a D y E tr) (tick:tr.ticks=1)
    (L:CodeAt b start pc stop dst done prog) (atPc:σ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M)
    (view:View sc u x.pre σ mapping m V M name) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      (match first x.pre with
       | none=> τ.pc.val=done
       | some k=> τ.pc.val=dst ∧ k=name (index τ 6) ∧
          Cuts.Pivot sc u x.pre true mapping m (index τ 4) (index τ 5) V M) ∧
      Preserve σ τ ∧ Engine sc u H' mapping K m r w V M ∧
      t+remainder x.pre r w≤alarm x tr r w := by
  have ready:ReadyClock sc u x.pre:=by
    have pre:=reached h.big h.even h.legal h.reached
    cases step.event with
    | edit | join | rise => contradiction
    | pulse c trail _ _ =>exact ⟨a.before c,pre.sweep trail⟩
    | release c trail _ _ _ _ _ _ _ =>exact ⟨a.before c,pre.sweep trail⟩
  obtain ⟨τ,Y,t,run,yes,preserve,eng,fee⟩:=pivot (C:=C) (I:=I) L atPc ready e view
  refine ⟨τ,Y,t,run,yes,preserve,eng,?_⟩
  rw [alarm,ite_eq_left tick]
  exact Nat.le_trans (Nat.add_le_add_right fee _) (pay ready.1 h.legal _ _)

#print axioms funded
end Clock.Cap
end WordAudit

