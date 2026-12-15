import WordClockHeapThread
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



namespace Seed

def firstNode : Tree A S→Nat→Nat→Nat
  | .leaf _,_,w=>w
  | .node _ l r,b,_=>firstNode l (b+4) (firstNode r (b+4+words l) b)

def jobs : Tree A S→Nat
  | .leaf _=>0
  | .node _ l r=>jobs l+jobs r+1

theorem jobs_le (t:Tree A S):jobs t+1≤2^FiveScanTree.depth t:=by
  induction t with
  | leaf=>exact Nat.le_refl _
  | node _ l r il ir =>
    have a:=Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_max_left (FiveScanTree.depth l) (FiveScanTree.depth r))
    have d:=Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_max_right (FiveScanTree.depth l) (FiveScanTree.depth r))
    rw [jobs,FiveScanTree.depth,Nat.pow_succ]
    omega

theorem nonzero (t:Tree A S) (big:9<base) (next:0<dst) :
    0<firstNode t base dst:=by
  induction t generalizing base dst with
  | leaf=>exact next
  | node _ l r il ir=>
    rw [firstNode];exact il (by omega) (ir (by omega) (by omega))

def Wired (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (σ:State b f) : Tree A S→Nat→Nat→Nat→Prop
  | .leaf v,q,p,_=>Sound sc u x mapping m V M price σ (Tree.leaf v:Tree A S) q p
  | .node k l r,q,p,d=>
    Node σ q (q+4) (q+4+words l) p ∧ Small b (q+4+words l+words r) ∧
    Wired sc u x mapping m V M price σ l (q+4) q (firstNode r (q+4+words l) q) ∧
    Wired sc u x mapping m V M price σ r (q+4+words l) q q ∧
    k=tie price (headKey l) (headKey r) ∧ index σ q=d

theorem Wired.keep (h:Wired sc u x mapping m V M price σ t base p dst)
    (same:Agrees σ τ base (words t)) :
    Wired sc u x mapping m V M price τ t base p dst := by
  induction t generalizing base p dst with
  | leaf v=>exact Sound.keep h same
  | node k l r il ir =>
    obtain ⟨raw,fit,a,c,e,out⟩:=h
    rw [words] at same
    exact ⟨raw.keep (fun i u v=>same _ (by omega) (by omega)),fit,
      il a (fun i u v=>same _ (by omega) (by omega)),
      ir c (fun i u v=>same _ (by omega) (by omega)),e,(same base (by omega) (by omega)).trans out⟩

theorem fresh (L:Route b start pc q stop prog) (atPc:σ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (nd:Node σ base (base+4) (base+4+words l₀) p)
    (fit:Small b (base+4+words l₀+words r₀))
    (a:Sound sc u x mapping m V M price σ l₀ (base+4) base)
    (c:Sound sc u x mapping m V M price σ r₀ (base+4+words l₀) base)
    (ptr:index σ 8=base) (link:index σ base=dst) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      τ.pc.val=(if dst=0 then stop else start) ∧ index τ 8=dst ∧
      Sound sc u x mapping m V M price τ (mend price l₀ r₀) base p ∧
      Touched σ τ base (words (mend price l₀ r₀)) ∧ Pins σ τ (mend price l₀ r₀) base ∧
      Engine sc u H' mapping K m r w V M ∧
      t≤20+trial l₀ r₀*(268+2427*r+209*w) := by
  obtain ⟨τ,Y,s,run,res,atP,out,eng,fee⟩:=node (C:=C) (I:=I) L atPc e zero nd ptr link a.packed.typed c.packed.typed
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
end Seed
end Clock.Heap
end WordAudit


