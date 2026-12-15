import WordClockHeapPending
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

namespace Clock.Heap
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} 
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}



variable {X Y:Lex P}


open WordAudit.Clock.Cap (Engine Offer)
open FiveScanTree (prefer)
variable {A:Type} {price:A→Lex P} {l z:Option A}


open Cap (Frame)




open FiveScanTree (Tree join)
variable {S:Type} {t l₀ r₀:Tree A S} {pt here:Nat}




open FiveScanTree (pop)
variable (price:A→Lex P) (step:S→Option (A×S))


variable {price step}
open WordClockTrace (repair)


variable {υ:State b f}

theorem notLeaf (t:Tree A S) (price:A→Lex P) (step:S→Option (A×S))
    (depth:0<FiveScanTree.depth t) :
    1<(pop (le price) step t).2 := by
  have pos (v:Tree A S):0<(pop (le price) step v).2:=by
    cases v with
    | leaf =>exact Nat.zero_lt_succ _
    | node =>rw [pop];split <;>exact Nat.zero_lt_succ _
  cases t with
  | leaf =>exact False.elim (Nat.lt_irrefl 0 depth)
  | node _ l r=>
    rw [pop];split
    · exact Nat.succ_lt_succ (pos l)
    exact Nat.succ_lt_succ (pos r)

theorem repairRoot (L:Route b start pc q stop prog) (atPc:τ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (h:Sound sc u x mapping m V M price σ t base 0)
    (depth:0<FiveScanTree.depth t)
    (fr:Local σ τ (owner price t base) 3)
    (leaf:Replaced sc u x mapping m V M price step τ t base 0)
    (ptr:index τ 8=index σ (owner price t base+3)) :
    ∃υ Y cost,Run C I prog ⟨τ,H⟩ (.step ⟨υ,Y⟩) cost ∧
      υ.pc.val=stop ∧ index υ 8=0 ∧
      Sound sc u x mapping m V M price υ (pop (le price) step t).1 base 0 ∧
      Touched τ υ base (words t) ∧ Pins τ υ t base ∧ Engine sc u Y mapping K m r w V M ∧
      cost+19 ≤ 19*(pop (le price) step t).2+
        (repair (le price) step t).length*(268+2427*r+209*w) := by
  rw [h.invariant.2.1] at ptr
  rcases h.pending fr leaf with ⟨eq,_⟩|⟨d,tax,steps,paid,ready⟩
  · have:=notLeaf t price step depth;omega
  obtain ⟨υ,Y,cost,run,atU,no,ok,fs,pin,eng,fee⟩:=climb (C:=C) (I:=I) L atPc e (fr.key.trans zero) ready ptr
  rw [sizePop] at fs
  unfold Pins at pin
  rw [sameRoots] at pin
  refine ⟨υ,Y,cost,run,by simpa using atU,no,ok,fs,pin,eng,?_⟩
  have:=Nat.mul_le_mul_right (268+2427*r+209*w) paid
  omega

#print axioms repairRoot
end Clock.Heap
end WordAudit


