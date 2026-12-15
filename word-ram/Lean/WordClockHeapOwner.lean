import WordClockHeapClimb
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

def owner : Tree A S→Nat→Nat
  | .leaf _,q=>q
  | .node _ l r,q=>if prefer (le price) (headKey l) (headKey r) then owner l (q+4)
      else owner r (q+4+words l)

def fromLeaf : Tree A S→Nat→Nat→Nat
  | .leaf _,_,p=>p
  | .node _ l r,q,_=>if prefer (le price) (headKey l) (headKey r) then fromLeaf l (q+4) q
      else fromLeaf r (q+4+words l) q

def item : Tree A S→Option (A×S)
  | .leaf v=>v
  | .node _ l r=>if prefer (le price) (headKey l) (headKey r) then item l else item r

def replace (t:Tree A S):= (item price t).bind fun v=>step v.2

theorem footprint (t:Tree A S) (n:Nat):
    n≤owner price t n ∧ owner price t n+5≤n+words t := by
  induction t generalizing n with
  | leaf v=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | node _ l r il ir=>
    have:=il (n+4);have:=ir (n+4+words l)
    rw [owner,words];split <;>omega

theorem sizePop (t:Tree A S) :
    words (pop (le price) step t).1=words t:=by
  induction t with
  | leaf => rfl
  | node _ l r il ir =>
    rw [pop,words]
    split
    · change 4+words (pop (le price) step l).1+words r=_
      rw [il]
    change 4+words l+words (pop (le price) step r).1=_
    rw [ir]

theorem sameRoots (t:Tree A S) :
    mutableRoot (pop (le price) step t).1=mutableRoot t:=by
  induction t with
  | leaf=>rfl
  | node _ l r il ir=>
    funext b i
    rw [pop,mutableRoot]
    split
    · change (i=b ∨ mutableRoot (pop (le price) step l).1 (b+4) i ∨
        mutableRoot r (b+4+words (pop (le price) step l).1) i)=_
      rw [il,sizePop]
    change (i=b ∨ mutableRoot l (b+4) i ∨
      mutableRoot (pop (le price) step r).1 (b+4+words l) i)=_
    rw [ir]

theorem trialDuel (l r:Tree A S):trial l r=(WordClockTrace.duel l r).length:=by
  unfold trial WordClockTrace.duel headKey
  cases FiveScanTree.top l <;> cases FiveScanTree.top r <;>rfl

variable {price}

theorem Sound.invariant (h:Sound sc u x mapping m V M price σ t base p) :
    (item price t).map Prod.fst=headKey t ∧
    index σ (owner price t base+3)=fromLeaf price t base p ∧
    ((headKey t).isSome→index σ base=owner price t base+1) := by
  induction t generalizing base p with
  | leaf v=>exact ⟨rfl,h.2⟩
  | node k l r il ir =>
    obtain ⟨_,_,a,c,key,eq⟩:=h
    obtain ⟨hl,fl,vl⟩:=il a
    obtain ⟨hr,fr,vr⟩:=ir c
    change _=k ∧ _ ∧ (k.isSome→_)
    rw [item,owner,fromLeaf,key,eq,tie,select]
    split
    · exact ⟨hl,fl,vl⟩
    exact ⟨hr,fr,vr⟩

def Replaced (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (step:S→Option (A×S)) (τ:State b f) (t:Tree A S) (n p:Nat) :=
  let home:=owner price t n
  Sound sc u x mapping m V M price τ (.leaf (replace price step t)) home (fromLeaf price t n p)

#print axioms Sound.invariant
end Clock.Heap
end WordAudit


