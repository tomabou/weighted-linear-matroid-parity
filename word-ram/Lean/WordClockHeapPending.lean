import WordClockHeapOwner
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

theorem Sound.pending (h:Sound sc u x mapping m V M price σ t base p)
    (fr:Local σ τ (owner price t base) 3)
    (leaf:Replaced sc u x mapping m V M price step τ t base p) :
    ((pop (le price) step t).2=1 ∧ fromLeaf price t base p=p ∧ Sound sc u x mapping m V M price τ (pop (le price) step t).1 base p) ∨
    (∃ a c, a+1=(pop (le price) step t).2 ∧ c≤(repair (le price) step t).length ∧
      Pending sc u x mapping m V M price τ (pop (le price) step t).1 base p
        (fromLeaf price t base p) a c) := by
  induction t generalizing base p with
  | leaf v=>exact .inl ⟨rfl,rfl,leaf⟩
  | node k l r il ir =>
    obtain ⟨nd,fit,hl,hr,_,_⟩:=h
    have big:=nd.big
    rw [words] at fit
    have fit':Small b (base+4+words l+words r):=fit.down (by omega)
    unfold Replaced replace at leaf
    rw [owner,item,fromLeaf] at leaf
    rw [owner] at fr
    right
    rw [pop,repair,fromLeaf]
    unfold headKey at fr leaf ⊢
    split
    next yes=>
      simp only [yes,ite_true,List.length_append] at leaf fr ⊢
      have fp:=footprint price l (base+4)
      have nd':=nd.keep (fr.quiet (by omega) (fit.down (by omega)) (by omega))
      have post:=hr.keep (fr.quiet (by omega) fit' (by omega))
      let l' := (pop (le price) step l).1
      have f:words l'=words l:=sizePop price step l
      have cost:=trialDuel l' r
      rw [←f] at nd' post fit'
      rcases il hl fr leaf with ⟨eq,addr,ok⟩|⟨a,c,len,paid,pg⟩
      · rw [addr];exact ⟨1,trial l' r,by omega,by dsimp only [l'] at *;omega,.join nd' fit' ok post⟩
      exact ⟨a+1,c+trial l' r,by omega,by dsimp only [l'] at *;omega,.left nd' fit' pg post⟩
    next no=>
      simp only [no,Bool.false_eq_true,ite_false,List.length_append] at leaf fr ⊢
      have fp:=footprint price r (base+4+words l)
      have nd':=nd.keep (fr.quiet (by omega) (fit.down (by omega)) (by omega))
      have post:=hl.keep (fr.quiet (by omega) (fit.down (by omega)) (by omega))
      let r' := (pop (le price) step r).1
      have f:words r'=words r:=sizePop price step r
      have cost:=trialDuel l r'
      rw [←f] at fit'
      rcases ir hr fr leaf with ⟨eq,addr,ok⟩|⟨a,c,len,paid,pg⟩
      · rw [addr];exact ⟨1,trial l r',by omega,by dsimp only [r'] at *;omega,.join nd' fit' post ok⟩
      exact ⟨a+1,c+trial l r',by omega,by dsimp only [r'] at *;omega,.right nd' fit' post pg⟩

#print axioms Sound.pending
end Clock.Heap
end WordAudit


