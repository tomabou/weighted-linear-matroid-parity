import WordClockHeapBuild
import WordClockHeapOverlay
import WordClockCapPivot
import WordClockFrame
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



theorem Fork.safe (L:Fork b pc q prog) : Fork b pc q (Scratch.fence prog) :=
  ⟨Scratch.within L.left rfl,Scratch.within L.right rfl⟩

theorem Route.safe (L:Route b start pc q stop prog) :
    Route b start pc q stop (Scratch.fence prog) :=
  ⟨Scratch.within L.load rfl,L.fork.safe,Scratch.within L.save rfl,L.exit⟩

theorem amendClean (L:Route b start pc q stop prog) (atPc:τ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M)
    (h:Sound sc u x mapping m V M price σ t base 0)
    (depth:0<FiveScanTree.depth t)
    (fr:Isolated σ τ base (words t) (owner price t base))
    (leaf:Replaced sc u x mapping m V M price step τ t base 0)
    (ptr:index τ 8=index σ (owner price t base+3)) :
    ∃υ Y cost,Run C I prog ⟨τ,H⟩ (.step ⟨υ,Y⟩) cost ∧ Scratch.Clean H Y ∧
      υ.pc.val=stop ∧ index υ 8=0 ∧
      Sound sc u x mapping m V M price υ (pop (le price) step t).1 base 0 ∧
      Touched τ υ base (words t) ∧ Pins τ υ t base ∧ Engine sc u Y mapping K m r w V M ∧
      cost+19 ≤ 19*(pop (le price) step t).2+
        (repair (le price) step t).length*(268+2427*r+209*w) := by
  obtain ⟨υ,Y,cost,run,rest⟩:=amend (C:=C) (I:=I) L.safe atPc e h depth fr leaf ptr
  obtain ⟨exec,clean⟩:=Scratch.replay run
  exact ⟨υ,Y,cost,exec,clean,rest⟩

namespace Seed
theorem Route.safe (L:Route b start pc q stop prog) :
    Route b start pc q stop (Scratch.fence prog) :=
  ⟨Scratch.within L.load rfl,L.fork.safe,Scratch.within L.save rfl,L.exit⟩

theorem buildClean (L:Route b start pc q stop prog)
    (atPc:σ.pc.val=launchPc start stop (firstNode t base dst))
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (wired:Wired sc u x mapping m V M price σ t base p dst)
    (ptr:index σ 8=firstNode t base dst) :
    ∃τ Y cost, Drive C I prog ⟨σ,H⟩ ⟨τ,Y⟩ cost ∧ Scratch.Clean H Y ∧
      τ.pc.val=launchPc start stop dst ∧ index τ 8=dst ∧
      Sound sc u x mapping m V M price τ t base p ∧
      Touched σ τ base (words t) ∧ Pins σ τ t base ∧ Engine sc u Y mapping K m r w V M ∧
      cost≤20*jobs t+(WordClockTrace.start t).length*(268+2427*r+209*w) := by
  obtain ⟨τ,Y,cost,run,rest⟩:=build (C:=C) (I:=I) L.safe atPc e zero wired ptr
  rcases run with ⟨eq,nil⟩|run
  · have h:H=Y:=congrArg Machine.file eq
    subst Y
    exact ⟨τ,H,cost,.inl ⟨eq,nil⟩,Scratch.Clean.same H,rest⟩
  obtain ⟨exec,clean⟩:=Scratch.replay run
  exact ⟨τ,Y,cost,.inr exec,clean,rest⟩
end Seed
#print axioms amendClean
#print axioms Seed.buildClean
end Clock.Heap

namespace Clock.Cap
open WordRAM.Native WordRAM.Ordinary WordRAM.Native.Probe
open WordClockMin
variable {M : Nat→Int} {K : Nat}
variable {start stop dst done pc f:Nat} {name:Nat→Nat}
   {mapping:Coord→Option Nat} {V:Store}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

theorem CodeAt.safe (L:CodeAt b start pc stop dst done prog) :
    CodeAt b start pc stop dst done (Scratch.fence prog) :=
  ⟨Scratch.within L.init rfl,Scratch.within L.find rfl,Scratch.within L.emit rfl,L.yes,L.no⟩

theorem pivotClean (L:CodeAt b start pc stop dst done prog) (atPc:σ.pc.val=start)
    (a:WordRAM.Native.Alarm.ReadyClock sc u x) (e:Engine sc u H mapping K m r w V M)
    (view:View sc u x σ mapping m V M name) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ Scratch.Clean H H' ∧
      (match first x with
       | none=> τ.pc.val=done
       | some k=> τ.pc.val=dst ∧ k=name (index τ 6) ∧
          Cuts.Pivot sc u x true mapping m (index τ 4) (index τ 5) V M) ∧
      Preserve σ τ ∧ Engine sc u H' mapping K m r w V M ∧
      t≤8+x.book.cs.length*(268+2427*r+209*w)+6*x.book.cs.length := by
  obtain ⟨τ,Y,cost,run,rest⟩:=pivot (C:=C) (I:=I) L.safe atPc a e view
  obtain ⟨exec,clean⟩:=Scratch.replay run
  exact ⟨τ,Y,cost,exec,clean,rest⟩

#print axioms pivotClean
end Clock.Cap
end WordAudit

