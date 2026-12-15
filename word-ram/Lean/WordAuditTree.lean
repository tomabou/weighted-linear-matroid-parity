import WordAuditBisect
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

namespace Foreign.Bisect
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


/-- Each record is a column pointer followed by right and left links.
These links depend only on the number of records, not the stored keys. -/
def tree : Nat→Nat→Nat→Nat→List Nat
  | 0,q,_,_=>[q,0,0]
  | d+1,q,n,p=>
    if n≤1 then [q,0,0] else
    let a:=n/2
    let l:=p+3
    let h:=p+6*a
    [q+a,h,l] ++ tree d q a l ++ tree d (q+a) (n-a) h

theorem count (d q n p:Nat) (lo:0<n) (hi:n≤2^d) : (tree d q n p).length+3=6*n := by
  induction d generalizing q n p with
  | zero=>rw [Nat.pow_zero] at hi;rw [show n=1 by omega];rfl
  | succ d ih=>
    rw [Nat.pow_succ] at hi
    by_cases small:n≤1
    · rw [tree,ite_eq_left small]
      simp;omega
    rw [tree,ite_eq_right small]
    have left:=ih q (n/2) (p+3) (by omega) (by omega)
    have right:=ih (q+n/2) (n-n/2) (p+6*(n/2)) (by omega) (by omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

structure Data (σ:State b f) (p:Nat) (xs:List Nat) : Prop where
  lo:7<p
  hi:Small b (p+xs.length)
  cells:Loaded σ p id xs

theorem Data.survives (t:Data σ base xs) (e:Frame σ τ) : Data τ base xs := by
  refine ⟨t.lo,t.hi,?_⟩
  intro d i hit
  have :=t.lo
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (t.hi.down (by omega)) (by omega) (by omega)]
  exact t.cells _ _ hit

theorem Data.cut (t:Data σ base (xs++ys)) :
    Data σ base xs ∧ Data σ (base+xs.length) ys := by
  have h:=t.hi
  rw [List.length_append] at h
  refine ⟨⟨t.lo,h.down (by omega),?_⟩,⟨by have:=t.lo;omega,h.down (by omega),?_⟩⟩
  · intro d i hit
    have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact t.cells _ _ (by rw [List.getElem?_append_left lt,hit])
  intro d i hit
  rw [Nat.add_assoc]
  exact t.cells _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit])

theorem Data.row (t:Data σ base [q,right,left]) : Row σ base q right left :=
  ⟨t.lo,t.hi.down (show base+2≤base+3 by omega),
    t.cells 0 q rfl,t.cells 1 right rfl,t.cells 2 left rfl⟩

theorem Data.root (t:Data σ base (tree (d+1) q n base)) (lo:1<n) (hi:n≤2^(d+1)) :
    let a:=n/2
    let l:=base+3
    let h:=base+6*a
    Row σ base (q+a) h l ∧ Data σ l (tree d q a l) ∧ Data σ h (tree d (q+a) (n-a) h) := by
  intro a l h
  rw [Nat.pow_succ] at hi
  rw [tree,ite_eq_right (by omega : ¬n≤1)] at t
  obtain ⟨r,s⟩:=t.cut
  obtain ⟨b,e⟩:=r.cut
  refine ⟨b.row,e,?_⟩
  have len:=(count d q a l (by unfold a;omega) (by unfold a;omega))
  rw [List.length_append] at s
  change Data σ (base+(3+(tree d q a l).length)) (tree d (q+a) (n-a) h) at s
  rw [show base+(3+(tree d q a l).length)=h by unfold h;omega] at s
  exact s

theorem kept (lo:7<q) (hi:Small b (q+xs.length)) (src:Loaded σ q name xs) (e:Frame σ τ) :
    Loaded τ q name xs := by
  intro d i hit
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (hi.down (by omega)) (by omega) (by omega)]
  exact src _ _ hit

theorem parts (src:Loaded σ q name xs) (a:Nat) :
    Loaded σ q name (xs.take a) ∧ Loaded σ (q+a) name (xs.drop a) := by
  constructor
  · intro d i hit
    have lt:d<(xs.take a).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_take] at lt
    rw [List.getElem?_take,ite_eq_left (by omega : d<a)] at hit
    exact src _ _ hit
  intro d i hit
  rw [List.getElem?_drop] at hit
  rw [Nat.add_assoc]
  exact src _ _ hit

#print axioms Data.root

/-- In the live branch the target exists. Use the first key of the right half,
so an exact hit always goes right and no final dense equality pass is needed. -/
theorem locate (h:Nat→Int) (t:Int) (rightHead:xs[n]?=some i)
    (order:xs.Pairwise (fun p q=>h p≤h q)) (mv:v∈xs) (hit:h v=t) :
    (h i≤t→v∈xs.drop n ∨ h i=h v ∧ i∈xs.drop n) ∧
    (¬h i≤t→v∈xs.take n) := by
  have next:(xs.drop n)[0]?=some i:=by rw [List.getElem?_drop,Nat.add_zero,rightHead]
  have mi:i∈xs.drop n:=List.mem_of_getElem? next
  have facts:=(List.pairwise_append.mp (show (xs.take n++xs.drop n).Pairwise
    (fun p q=>h p≤h q) by rw [List.take_append_drop];exact order))
  have side:v∈xs.take n ∨ v∈xs.drop n:=List.mem_append.mp (by rw [List.take_append_drop];exact mv)
  constructor
  · intro yes
    rcases side with l|r
    · have :=facts.2.2 v l i mi
      exact .inr ⟨by omega,mi⟩
    exact .inl r
  intro no
  rcases side with l|r
  · exact l
  have lower:h i≤h v:=by
    have ord:=facts.2.1
    cases e:xs.drop n with
    | nil=>rw [e] at r;simp at r
    | cons z zs=>
      rw [e] at next ord r
      simp only [List.getElem?_cons_zero,Option.some.injEq] at next
      subst z
      rcases List.mem_cons.mp r with rfl|rest
      · exact Int.le_refl _
      exact (List.pairwise_cons.mp ord).1 v rest
  omega

#print axioms locate
#print axioms parts
end Foreign.Bisect
end WordAudit
