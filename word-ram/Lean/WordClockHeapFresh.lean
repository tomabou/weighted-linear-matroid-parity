import WordClockHeapLayout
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


structure Local (σ τ:State b f) (lo len:Nat) : Prop where
  key:index τ 2=index σ 2
  keep:∀i,Small b i→9<i→(i<lo ∨ lo+len≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

structure Touched (σ τ:State b f) (lo len:Nat) : Prop extends Local σ τ lo len where
  dims:∀i,Small b i→i<2→index τ i=index σ i
  limit:∀i,Small b i→9<i→index τ i=index σ i ∨ index τ i<lo+len

theorem Pack.below (v:Pack sc u x mapping m V M price σ base n l)
    (pos:0<n) : index σ base<base+n:=by
  cases l with
  | none =>
    have eq:index σ base=0:=v.typed;omega
  | some =>have:=v.localRow rfl;omega

theorem Touched.before {υ:State b f} {a d:Nat} (s:Touched σ τ a d) (t:Touched τ υ base n)
    (lo:base≤a) (hi:a+d≤base+n) : Touched σ υ base n :=
  ⟨⟨t.key.trans s.key,fun i h k o=>(t.keep i h k o).trans (s.keep i h k (by omega)),
    t.data.trans s.data,t.out.trans s.out⟩,fun i h k=>(t.dims i h k).trans (s.dims i h k),
    fun i h k=>by have:=t.limit i h k;have:=s.limit i h k;omega⟩

theorem Local.quiet (s:Local σ τ base n) {i d:Nat}
    (lo:9<i) (hi:Small b (i+d)) (away:i+d≤base ∨ base+n≤i) : Agrees σ τ i d :=
  fun j a _=>s.keep j (hi.down (by omega)) (by omega) (by omega)

theorem Update.quiet (s:Update σ τ base j) {i d:Nat}
    (lo:base<i) (large:9<base) (hi:Small b (i+d)) : Agrees σ τ i d :=
  fun z _ _=>s.keep z (hi.down (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

def trial (l r:Tree A S) :=
  if (headKey l).isSome && (headKey r).isSome then 1 else 0

def mend (price:A→Lex P) (l r:Tree A S) := join (le price) l r

theorem pairWords (price:A→Lex P) (l r:Tree A S) :
    words (mend price l r)=4+words l+words r:=rfl

/-- Exactly the internal first cells.  All five words of a leaf, including
its payload address, remain outside this support. -/
def mutableRoot : Tree A S→Nat→Nat→Prop
  | .leaf _,_,_=>False
  | .node _ l r,b,i=> i=b ∨ mutableRoot l (b+4) i ∨ mutableRoot r (b+4+words l) i

def Pins (σ τ:State b f) (t:Tree A S) (base:Nat) :=
  ∀i,Small b i→9<i→¬mutableRoot t base i→index τ i=index σ i

theorem Pins.onLeft {υ:State b f} {root:Option A}
    (s:Pins σ τ l₀ (base+4)) (t:Pins τ υ (.node root l₀ r₀) base) :
    Pins σ υ (.node root l₀ r₀) base :=
  fun i h d e=>(t i h d e).trans (s i h d (fun q=>e (Or.inr (Or.inl q))))

theorem Pins.onRight {υ:State b f} {root:Option A}
    (s:Pins σ τ r₀ (base+4+words l₀)) (t:Pins τ υ (.node root l₀ r₀) base) :
    Pins σ υ (.node root l₀ r₀) base :=
  fun i h d e=>(t i h d e).trans (s i h d (fun q=>e (Or.inr (Or.inr q))))

theorem fresh (L:Route b start pc q stop prog) (atPc:σ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (nd:Node σ base (base+4) (base+4+words l₀) p)
    (fit:Small b (base+4+words l₀+words r₀))
    (a:Sound sc u x mapping m V M price σ l₀ (base+4) base)
    (c:Sound sc u x mapping m V M price σ r₀ (base+4+words l₀) base)
    (ptr:index σ 8=base) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      τ.pc.val=(if p=0 then stop else start) ∧ index τ 8=p ∧
      Sound sc u x mapping m V M price τ (mend price l₀ r₀) base p ∧
      Touched σ τ base (words (mend price l₀ r₀)) ∧ Pins σ τ (mend price l₀ r₀) base ∧
      Engine sc u H' mapping K m r w V M ∧
      t≤19+trial l₀ r₀*(268+2427*r+209*w) := by
  obtain ⟨τ,Y,s,run,res,atP,out,eng,fee⟩:=node (C:=C) (I:=I) L atPc e zero nd ptr a.packed.typed c.packed.typed
  have big:=nd.big
  have lpos:=minimum l₀;have rpos:=minimum r₀
  have A:=out.quiet (i:=base+4) (d:=words l₀) (by omega) big (fit.down (by omega))
  have B:=out.quiet (i:=base+4+words l₀) (d:=words r₀) (by omega) big fit
  refine ⟨τ,Y,s,run,res,atP,?_,?_,?_,eng,?_⟩
  · refine ⟨nd.keep (out.quiet (by omega) big (fit.down (by omega))),?_,a.keep A,c.keep B,rfl,?_⟩
    · change Small b (base+(4+words l₀+words r₀));exact fit.down (by omega)
    rw [A (base+4) (by omega) (by omega),B (base+4+words l₀) (by omega) (by omega)]
    exact out.cell
  · refine ⟨⟨out.keep _ (fit.down (by omega)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega),?_,out.data,out.out⟩,?_,?_⟩
    · intro i h gt apart
      rw [pairWords] at apart
      exact out.keep _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i h gt
      exact out.keep _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro i h gt
    by_cases eq:i=base
    · subst i;right
      have va:=a.packed.below (by omega)
      have vb:=c.packed.below (by omega)
      rw [out.cell,pairWords,select];split <;>omega
    exact .inl (out.keep _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eq)
  · intro i h d away
    exact out.keep _ h (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun eq=>away (Or.inl eq))
  unfold trial
  split
  next h=>rw [ite_eq_left h] at fee;rw [Nat.one_mul];exact fee
  next h=>rw [ite_eq_right h] at fee;rw [Nat.zero_mul];exact fee

#print axioms fresh
end Clock.Heap
end WordAudit


