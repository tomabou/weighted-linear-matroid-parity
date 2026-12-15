import PortAliasSettled
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A wheel's even addresses are immutable input pairs. Odd addresses
are cut keys, not endpoint labels. Conjugating only the odd addresses
preserves both positive and negative face evidence. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}

open PortChart.Street (Wheel)

def odd (f : Nat→Nat) (i : Nat) := if i%2=0 then i else 2*f (i/2)+1

theorem cancelOdd {f d : Nat→Nat} (cancel : ∀i,f (d i)=i) (i : Nat) :
    odd f (odd d i)=i := by
  by_cases v : i%2=0
  · simp [odd,v]
  rw [odd,odd,if_neg v,if_neg (by omega),show (2*d (i/2)+1)/2=d (i/2) by omega,cancel]
  omega

def weave (a : Alias) : Alias := ⟨odd a.put,odd a.get,cancelOdd a.decode,cancelOdd a.encode⟩

theorem plainAddr (a : Alias) (i : Nat) : (weave a).put (2*i)=2*i := if_pos (by omega)

theorem childAddr (a : Alias) (i : Nat) :
    (weave a).put (2*i+1)=2*a.put i+1 := by
  change odd a.put (2*i+1)=_
  rw [odd,if_neg (by omega),show (2*i+1)/2=i by omega]

def wheel (a : Alias) (z : Wheel) : Wheel where
  use i := z.use (a.get i)
  own i := a.put (z.own i)
  side i := z.side (a.get i)
  total := z.total

variable {z : Wheel} {A : Nat→Prop} {σ f q : Nat→Int} {d : Bool} {price : Lex P}

theorem aliasSlot (a : Alias) :
    (wheel a z).Slot A (a.put k) i ↔ z.Slot A k i := by
  simp only [Wheel.Slot,wheel,a.put_eq]

theorem aliasAgree (a : Alias) :
    (wheel a z).Agree A (a.put k) f q ↔ z.Agree A k f q := by
  simp only [Wheel.Agree,aliasSlot]

theorem simple (a : Alias) (v : z.Simple A σ k) : (wheel a z).Simple A σ (a.put k) := by
  constructor
  · exact fun _ m ne=>v.clean _ ((aliasSlot a).mp m) ne
  rw [a.every]
  simp only [aliasAgree]
  simpa only [wheel,a.decode,ne_eq,a.put_eq] using v.views

theorem polar (a : Alias) (v : z.Polar L σ A) : (wheel a z).Polar L σ A := by
  refine ⟨?_,v.scope,?_,?_,?_,v.silent,?_,?_,?_⟩
  · simpa only [wheel,a.decode] using v.active
  · exact fun i m=>v.digits _ m
  · rw [a.every]
    simp only [aliasAgree]
    simpa only [wheel,a.decode] using v.blanks
  · rw [a.every]
    simpa only [wheel,a.decode,ne_eq,a.put_eq] using v.sum
  · rw [a.every]
    simp only [aliasSlot]
    simpa only [wheel,a.decode] using v.odd
  · rw [a.every]
    intro i
    rw [a.every]
    intro j
    rw [a.every]
    simp only [aliasAgree]
    simpa only [wheel,a.decode,ne_eq,a.put_eq] using v.binary i j
  rw [a.every]
  intro i
  rw [a.every]
  intro j
  rw [a.every]
  simp only [aliasAgree]
  simpa only [wheel,a.decode,ne_eq,a.put_eq] using v.triangle i j

theorem traced (a : Alias) (v : z.Trace L σ A k d f) :
    (wheel a z).Trace L σ A (a.put k) d f := by
  refine ⟨?_,?_,v.silent,?_,?_,?_⟩
  · simpa only [wheel,a.decode] using v.member
  · simpa only [wheel,a.decode,ne_eq,a.put_eq] using v.external
  · simpa only [aliasSlot] using v.legal
  · simpa only [aliasSlot] using v.nonempty
  exact fun e=>(aliasAgree a).mpr (v.internal e)

theorem wheelChart (a : Alias) (v : z.Chart L σ A) : (wheel a z).Chart L σ A := by
  obtain ⟨k,e,p⟩:=v.origin
  refine ⟨polar a v.rule,⟨a.put k,e,?_,?_,fun off=>simple a (p.safe off)⟩,v.span,v.signs⟩
  · simpa only [wheel,a.decode] using p.key
  simpa only [wheel,a.decode] using p.zero

theorem certified (a : Alias) (v : z.Certified L σ A sc price) :
    (wheel a z).Certified L σ A sc price := by
  obtain ⟨j,d,f,p,s,q⟩:=v
  exact ⟨_,_,_,traced a p,fun e=>simple a (s e),q⟩

#print axioms wheelChart
#print axioms certified
end PortChart.Exit.Compact
