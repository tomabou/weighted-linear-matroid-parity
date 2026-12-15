import WordClockHeapSave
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
abbrev headKey {A S:Type} (t:Tree A S) := FiveScanTree.top t
variable {S:Type} {t l₀ r₀:Tree A S} {pt here:Nat}

def words : Tree A S→Nat
  | .leaf _=>5
  | .node _ l r=>4+words l+words r

theorem minimum (t:Tree A S):3≤words t:=by
  cases t <;> rw [words] <;> omega

theorem memory (t:Tree A S):words t+4≤9*2^FiveScanTree.depth t:=by
  induction t with
  | leaf =>exact Nat.le_refl _
  | node _ l r il ir =>
    have a:=Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_max_left (FiveScanTree.depth l) (FiveScanTree.depth r)))
    have d:=Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_max_right (FiveScanTree.depth l) (FiveScanTree.depth r)))
    rw [words,FiveScanTree.depth,Nat.pow_succ]
    omega

structure Pack (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (σ:State b f) (base len:Nat) (key:Option A) : Prop where
  big:9<base
  fits:Small b (base+len)
  typed:tag σ sc u x mapping m V M price (index σ base) key
  localRow:key.isSome→base<index σ base ∧ index σ base+1<base+len

def Sound (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (σ:State b f) : Tree A S→Nat→Nat→Prop
  | .leaf v,q,p=>Pack sc u x mapping m V M price σ q 5 (v.map Prod.fst) ∧
    index σ (q+3)=p ∧ ((v.map Prod.fst).isSome→index σ q=q+1)
  | .node k l r,q,p=>
    Node σ q (q+4) (q+4+words l) p ∧ Small b (q+words (Tree.node k l r)) ∧
    Sound sc u x mapping m V M price σ l (q+4) q ∧
    Sound sc u x mapping m V M price σ r (q+4+words l) q ∧
    k=tie price (headKey l) (headKey r) ∧
    index σ q=select price (headKey l) (headKey r) (index σ (q+4)) (index σ (q+4+words l))

theorem Sound.packed (h:Sound sc u x mapping m V M price σ t base p):
    Pack sc u x mapping m V M price σ base (words t) (headKey t) := by
  induction t generalizing base p with
  | leaf v=>exact h.1
  | node k l r il ir =>
    obtain ⟨raw,fit,a,c,e,out⟩:=h
    have lhs:=il a
    have rhs:=ir c
    refine ⟨raw.big,fit,?_,?_⟩
    · change tag _ _ _ _ _ _ _ _ _ _ k
      rw [e,out,tie,select]
      split
      · exact lhs.typed
      exact rhs.typed
    change k.isSome→_
    rw [e,out,tie,select,words]
    split
    · intro h
      have:=lhs.localRow h;omega
    intro h;have:=rhs.localRow h;omega

def Agrees (σ τ:State b f) (lo len:Nat) :=
  ∀i,lo≤i → i<lo+len → index τ i=index σ i

theorem Pack.keep (h:Pack sc u x mapping m V M price σ base n l)
    (same:Agrees σ τ base n) (pos:0<n) :
    Pack sc u x mapping m V M price τ base n l := by
  obtain ⟨a,b,typed,g⟩:=h
  have eq:=same base (Nat.le_refl _) (by omega)
  refine ⟨a,b,?_,by rw [eq];exact g⟩
  rw [eq]
  cases l with
  | none=>exact typed
  | some k=>
    have v:=g rfl
    obtain ⟨big,lo,hi,i,j,v₁,v₂,qt,c,d⟩:=typed
    refine ⟨big,lo,hi,i,j,v₁,v₂,qt,?_,?_⟩
    · rw [same _ (by omega) (by omega)];exact c
    rw [same _ (by omega) (by omega)];exact d

theorem Node.keep (h:Node σ n left right p)
    (same:Agrees σ τ (n+1) 3) :
    Node τ n left right p := by
  refine ⟨h.big,h.lo,h.hi,h.space,?_,?_,?_⟩
  · rw [same _ (by omega) (by omega)];exact h.child₁
  · rw [same _ (by omega) (by omega)];exact h.child₂
  rw [same _ (by omega) (by omega)];exact h.parent

theorem Sound.keep (h:Sound sc u x mapping m V M price σ t base p)
    (same:Agrees σ τ base (words t)) :
    Sound sc u x mapping m V M price τ t base p := by
  induction t generalizing base p with
  | leaf v=>
    rw [words] at same
    refine ⟨Pack.keep h.1 same (by decide),?_,?_⟩
    · rw [same (base+3) (by omega) (by omega)];exact h.2.1
    rw [same base (by omega) (by omega)];exact h.2.2
  | node k l r il ir =>
    obtain ⟨raw,fit,a,c,e,out⟩:=h
    rw [words] at same
    have := minimum r
    refine ⟨raw.keep (fun i u v=>same _ (by omega) (by omega)),fit,
      il a (fun i u v=>same _ (by omega) (by omega)),
      ir c (fun i u v=>same _ (by omega) (by omega)),e,?_⟩
    rw [same base (by omega) (by omega),same (base+4) (by omega) (by omega),
      same (base+4+words l) (by omega) (by omega)]
    exact out

#print axioms Sound.packed
#print axioms Sound.keep
end Clock.Heap
end WordAudit

