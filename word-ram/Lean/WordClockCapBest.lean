import WordClockCapFold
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

namespace Clock.Cap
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



variable {X Y:Lex P}


variable {amount:Nat→Lex P}


open WordClockMin (falling stable)

def select (amount:Nat→Lex P) : List Nat→Option Nat
  | [] => none
  | j::xs => some (champ amount j xs)

theorem snoc (amount:Nat→Lex P) (ys:List Nat) (i:Nat) :
    select amount (ys++[i])=some (match select amount ys with
      | none=>i
      | some j=>winBy amount i j) := by
  cases ys with
  | nil => rfl
  | cons j ys => simp only [List.cons_append,select,champ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem best (ok:Nat→Bool) (amount:Nat→Lex P) (ys:List Nat) :
    select amount (ys.filter ok).reverse = ParityEnumerate.best ok amount ys := by
  induction ys with
  | nil=>rfl
  | cons j ys ih =>
    rw [ParityEnumerate.best,List.filter_cons]
    cases eq:ok j
    · simpa only [eq,Bool.false_eq_true,ite_false] using ih
    simp only [ite_true,List.reverse_cons,snoc,ih]
    cases ParityEnumerate.best ok amount ys
    · rfl
    simp only [winBy]
    split <;>rfl

def queue (x:Sheet F P) := (x.book.cs.filter (falling x)).reverse

theorem ready (x:Sheet F P) : select (bid x) (queue x)=first x :=
  best (falling x) (bid x) x.book.cs

theorem empty (h:queue x=[]) :
    first x=none ∧ x.book.winner x.line.desk x.line.mark=none := by
  rw [←WordClockMin.stable,←ready,h];exact ⟨rfl,rfl⟩

structure Row (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (i j k:Nat) : Prop where
  leg₁:7<i
  leg₂:7<j
  fit₁:Small b i
  fit₂:Small b j
  left:Alarm.Label sc (Ground u) V M mapping m (index σ i) (capLegs x k).1
  right:Alarm.Label sc (Ground u) V M mapping m (index σ j) (capLegs x k).2
  address:name i=k

theorem Row.bind (h:Row sc u x σ mapping m V M name i j k)
    (a:Ready sc u x) (mk:k∈queue x) :
    Bundle sc u x σ mapping m V M name (bid x) i j k := by
  obtain ⟨q,ok⟩:=List.mem_filter.mp (List.mem_reverse.mp mk)
  exact ⟨⟨h.leg₁,h.leg₂,h.fit₁,h.fit₂,_,_,quoteCap a q ok,h.left,h.right⟩,h.address⟩

theorem Row.keep (h:Row sc u x σ mapping m V M name i j k)
    (e:Frame σ τ) : Row sc u x τ mapping m V M name i j k := by
  refine ⟨h.leg₁,h.leg₂,h.fit₁,h.fit₂,?_,?_,h.address⟩
  · have:=h.leg₁
    rw [e.keep _ h.fit₁ (by omega) (by omega) (by omega) (by omega)];exact h.left
  have:=h.leg₂
  rw [e.keep _ h.fit₂ (by omega) (by omega) (by omega) (by omega)];exact h.right

structure Runway (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (xs:List Nat) : Prop where
  count:index σ 5=index σ 3+xs.length
  size:Small b (index σ 4+xs.length)
  first:index σ 6+1=index σ 3
  second:index σ 7+1=index σ 4
  values:∀t k,(queue x)[t]?=some k→
    Row sc u x σ mapping m V M name (index σ 6+t) (index σ 7+t) k

theorem winner (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (a:Ready sc u x) (e:Engine sc u H mapping K m r w V M)
    (on:queue x=j::xs)
    (cells:Runway sc u x σ mapping m V M name xs) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=stop ∧
      x.book.winner x.line.desk x.line.mark = some (name (index τ 6)) ∧
      Row sc u x τ mapping m V M name (index τ 6) (index τ 7) (name (index τ 6)) ∧
      (∃d,d<(queue x).length ∧ index τ 6=index σ 6+d ∧ index τ 7=index σ 7+d) ∧
      Frame σ τ ∧ Engine sc u H' mapping K m r w V M ∧
      t≤1+x.book.cs.length*(268+2427*r+209*w)+6*x.book.cs.length := by
  have tape:Tape sc u x σ mapping m V M name (bid x) xs:=by
    refine ⟨cells.count,cells.size,?_⟩
    intro i k atI
    have mem:(queue x)[i+1]?=some k:=by simpa [on] using atI
    rw [←cells.first,←cells.second,Nat.add_assoc,Nat.add_assoc (index σ 7),Nat.add_comm 1]
    exact (cells.values _ _ mem).bind a (List.mem_of_getElem? mem)
  have fst:(queue x)[0]?=some j:=by rw [on];rfl
  obtain ⟨τ,Y,t,run,atT,win,src,fr,eng,fee⟩:=
    fold (C:=C) (I:=I) L atPc fin e tape ((cells.values _ _ fst).bind a (List.mem_of_getElem? fst))
  have res:x.book.winner x.line.desk x.line.mark = some (name (index τ 6)):=by
    rw [←WordClockMin.stable,←ready,on,win.address];rfl
  have theSrc:∃d,d<(queue x).length ∧ index τ 6=index σ 6+d ∧ index τ 7=index σ 7+d:=by
    rw [on,List.length_cons]
    have:=cells.first;have:=cells.second
    rcases src with ⟨e,f⟩|⟨z,h,e,f⟩
    · exact ⟨0,by omega,e,f⟩
    exact ⟨z+1,by omega,by omega,by omega⟩
  refine ⟨τ,Y,t,run,atT,res,?_,theSrc,fr,eng,?_⟩
  · obtain ⟨z,h,e,f⟩:=theSrc
    have row:=(cells.values z _ (List.getElem?_eq_getElem h)).keep fr
    rw [e,f,row.address];exact row
  have le:xs.length≤x.book.cs.length:=by
    have temp:=(List.length_filter_le (falling x) x.book.cs)
    rw [←List.length_reverse,show (x.book.cs.filter (falling x)).reverse=j::xs from on,List.length_cons] at temp
    omega
  have gain:=Nat.mul_le_mul_right (274+2427*r+209*w) le
  rw [show 274+2427*r+209*w=(268+2427*r+209*w)+6 by omega,
      Nat.mul_add x.book.cs.length, Nat.mul_comm x.book.cs.length 6] at gain
  rw [show 274+2427*r+209*w=(268+2427*r+209*w)+6 by omega] at fee
  omega

#print axioms winner
end Clock.Cap
end WordAudit

