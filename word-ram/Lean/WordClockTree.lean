import WordClockBisect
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

namespace Clock.Cuts
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

/-- A clock cut finds one of n+1 gaps. The dummy before the sorted
labels has offset zero. Compare the median actual label, never the dummy.
Upper and lower cuts exchange link order to include the correct ties. -/
def tree (up:Bool) : Nat→Nat→Nat→Nat→List Nat
  | 0,q,_,_=>[q,0,0]
  | d+1,q,n,p=>
    if n=0 then [q,0,0] else
    let a:=n/2
    let l:=p+3
    let h:=p+6*(a+1)
    [q+1+a,if up then l else h,if up then h else l] ++
      tree up d q a l ++ tree up d (q+1+a) (n-(a+1)) h

theorem count (d q n p:Nat) (hi:n<2^d) : (tree up d q n p).length=6*n+3 := by
  induction d generalizing q n p with
  | zero=>rw [Nat.pow_zero] at hi;rw [show n=0 by omega];rfl
  | succ d ih=>
    rw [Nat.pow_succ] at hi
    by_cases small:n=0
    · rw [tree,ite_eq_left small]
      simp;omega
    rw [tree,ite_eq_right small]
    have left:=ih q (n/2) (p+3) (by omega)
    have right:=ih (q+1+n/2) (n-(n/2+1)) (p+6*(n/2+1)) (by omega)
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


theorem Data.root (t:Data σ base (tree up (d+1) q n base)) (lo:0<n) (hi:n<2^(d+1)) :
    let a:=n/2
    let l:=base+3
    let h:=base+6*(a+1)
    Row σ base (q+1+a) (if up then l else h) (if up then h else l) ∧
      Data σ l (tree up d q a l) ∧ Data σ h (tree up d (q+1+a) (n-(a+1)) h) := by
  intro a l h
  rw [Nat.pow_succ] at hi
  rw [tree,ite_eq_right (by omega : ¬n=0)] at t
  obtain ⟨r,s⟩:=t.cut
  obtain ⟨b,e⟩:=r.cut
  refine ⟨b.row,e,?_⟩
  have len:=(count (up:=up) d q a l (by unfold a;omega))
  rw [List.length_append] at s
  change Data σ (base+(3+(tree up d q a l).length)) (tree up d (q+1+a) (n-(a+1)) h) at s
  rw [show base+(3+(tree up d q a l).length)=h by unfold h;omega] at s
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
#print axioms count
end Clock.Cuts
end WordAudit
