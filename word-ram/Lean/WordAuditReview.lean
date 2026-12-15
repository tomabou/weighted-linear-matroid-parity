import WordAuditRelease
import WordCPUFork
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Foreign.Notify
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

def entry (x:Sheet F P) (k:Nat) := x.pre.line.desk.s.entry (x.book.stalk k)

def pairBit : Expr :=
  .mul (.load .label (.reg .ti) (.reg .blk) (.reg .dig))
       (.load .coeff (.reg .ti) (.reg .blk) (.reg .inner))

def review : Expr :=
  .fold .ti .hit (.add (.reg .labels) (.reg .labels))
    (.test pairBit (.reg .hit) (.reg .scale))

def direct : Expr := .load .label (.reg .outer) (.reg .seen) (.reg .dig)

structure Panel (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (h:Mem b) (c g e:Nat) : Prop where
  child:∀i<2*grand u,WordRAM.get h .label i 4 c=bit (x.book.sets j i)
  real:∀i<2*grand u,WordRAM.get h .coeff i 4 g=bit (decide (i∈bitReal sc u x.pre.line x.book k))
  gate:WordRAM.get h .label e 5 c=bit (x.book.sets j (entry x k))
  size:Small b (2*grand u)

structure CursorRegs (ρ:Env b) (n c g e:Nat) : Prop where
  one:atReg ρ .scale (1:Nat)
  child:atReg ρ .dig c
  count:atReg ρ .labels n
  parent:atReg ρ .inner g
  gate:atReg ρ .outer e
  four:atReg ρ .blk (4:Nat)
  five:atReg ρ .seen (5:Nat)

variable {e:Nat}

theorem reveals (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (p:Panel sc u x k j mem c g e) (s:CursorRegs ρ (grand u) c g e) :
    Eval mem ρ review (bit (revealed sc u x k j)) (6+28*grand u) ∧
    Eval mem ρ direct (bit (x.book.sets j (entry x k))) 4 := by
  constructor
  · let A:=bitReal sc u x.pre.line x.book k
    let test:=fun i=>x.book.sets j i && decide (i∈A)
    let on:=fun n=>(List.range n).any test
    have ev (n:Nat) (lt:n<2*grand u) (z:Int) :
        Eval mem (bind2 ρ .ti .hit n z) pairBit (bit (test n)) 9 :=by
      have ix:atReg (bind2 ρ .ti .hit n z) .ti n:=
        counter (p.size.down (by omega)) (by decide)
      have four:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.four (by decide) (by decide)
      have child:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.child (by decide) (by decide)
      have parent:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.parent (by decide) (by decide)
      have f:Fits b (bit (test n)):=by
        unfold bit;split
        · exact s.one.fit
        exact fits_zero
      have convert:bit (test n)=WordRAM.get mem .label n 4 c*WordRAM.get mem .coeff n 4 g:=by
        rw [p.child _ lt,p.real _ lt]
        unfold test A
        cases x.book.sets j n <;> simp [bit]
      rw [convert] at f ⊢
      exact .mul (.load (var_read ix) (var_read four) (var_read child))
        (.load (var_read ix) (var_read four) (var_read parent)) f
    have run (n:Nat) (le:n≤2*grand u) : Iter mem ρ .ti .hit
        (.test pairBit (.reg .hit) (.reg .scale)) n (bit (on n)) (1+14*n) :=by
      induction n with
      | zero=>exact .start
      | succ n ih=>
        have fit:Fits b (bit (on n)):=by unfold bit;split;exact s.one.fit;exact fits_zero
        have item:=ev n le (bit (on n))
        have source:=ih (by omega)
        rw [show 1+14*(n+1)=1+14*n+11+3 by omega]
        refine .step source (p.size.down (by omega)) fit ?_
        have next:on (n+1)=(on n || test n):=by simp [on,List.range_succ]
        rw [next]
        cases hit:test n with
        | false=>
          rw [hit] at item
          rw [Bool.or_false]
          exact .yes item (var_read (accumulator fit))
        | true=>
          rw [hit] at item
          rw [Bool.or_true]
          exact .no item (by decide) (var_read (saved s.one (by decide) (by decide)))
    have h:on (2*grand u)=revealed sc u x k j:=by
      have core:=PortEpoch.Physical.Sparse.doorBits pre.state.toRoundInvariant sites.mem sites.pay
      apply Bool.eq_iff_iff.mpr
      simp only [on,test,A,revealed,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨i,_,ok,mem⟩=>⟨i,mem,ok⟩,fun ⟨i,mem,ok⟩=>⟨i,((core.plain i).mp mem).2,ok,mem⟩⟩
    have cnt:Eval mem ρ (.add (.reg .labels) (.reg .labels)) ((2*grand u:Nat):Int) 3:=by
      have small:=nat_fits p.size
      rw [Nat.two_mul,Int.natCast_add] at small ⊢
      exact .add (var_read s.count) (var_read s.count) small
    rw [←h,show 6+28*grand u=3+(1+14*(2*grand u))+2 by omega]
    exact .fold cnt (run _ (Nat.le_refl _))
  rw [←p.gate]
  exact .load (var_read s.gate) (var_read s.five) (var_read s.child)

#print axioms reveals
end Foreign.Notify
end WordAudit
