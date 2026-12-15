import WordClockHeapRepair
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


def overlay (σ τ:State b f) (lo n:Nat) : State b f :=
  {τ with ix:=fun i=>if lo≤i.val ∧ i.val<lo+n then σ.ix i else τ.ix i}

theorem installed (σ τ:State b f) (lo n:Nat) (fit:Small b (lo+n)) :
    Agrees σ (overlay σ τ lo n) lo n := by
  intro i a c
  have hi:Small b i:=fit.down (by omega)
  simp [index,overlay,idx_eq hi,a,c]

structure Isolated (σ τ:State b f) (base len pos:Nat) : Prop where
  zero:index τ 2=0
  cells:∀i,base≤i→i<base+len→(i<pos ∨ pos+3≤i)→index τ i=index σ i

theorem Isolated.restore (s:Isolated σ τ base n i) (large:9<base) :
    Local (overlay σ τ base n) τ i 3 := by
  refine ⟨?_,?_,rfl,rfl⟩
  · have : (idx b 2).val<base:=by
      rw [show idx b 2=idx b 2 from rfl]
      simp only [idx]
      have := Nat.mod_le 2 (2^b)
      omega
    simp [index,overlay,Nat.not_le_of_gt this]
  intro j h _ apart
  simp only [index,overlay,idx_eq h]
  split
  next ctx=>exact s.cells _ ctx.1 ctx.2 apart
  rfl

theorem amend (L:Route b start pc q stop prog) (atPc:τ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M)
    (h:Sound sc u x mapping m V M price σ t base 0)
    (depth:0<FiveScanTree.depth t)
    (fr:Isolated σ τ base (words t) (owner price t base))
    (leaf:Replaced sc u x mapping m V M price step τ t base 0)
    (ptr:index τ 8=index σ (owner price t base+3)) :
    ∃υ Y cost,Run C I prog ⟨τ,H⟩ (.step ⟨υ,Y⟩) cost ∧
      υ.pc.val=stop ∧ index υ 8=0 ∧
      Sound sc u x mapping m V M price υ (pop (le price) step t).1 base 0 ∧
      Touched τ υ base (words t) ∧ Pins τ υ t base ∧ Engine sc u Y mapping K m r w V M ∧
      cost+19 ≤ 19*(pop (le price) step t).2+
        (repair (le price) step t).length*(268+2427*r+209*w) := by
  have o:=installed σ τ base (words t) h.packed.fits
  have aux:=h.keep o
  have tr:=fr.restore h.packed.big
  obtain ⟨left,right⟩:=footprint price t base
  have p:=o (owner price t base+3) (by omega) (by omega)
  rw [←p] at ptr
  obtain ⟨υ,Y,cost,run,atU,next,out,touch,pin,eng,fee⟩:=repairRoot (C:=C) (I:=I) L atPc e
    (tr.key.symm.trans fr.zero) aux depth tr leaf ptr
  exact ⟨υ,Y,cost,run,atU,next,out,touch,pin,eng,fee⟩

#print axioms amend
end Clock.Heap
end WordAudit


