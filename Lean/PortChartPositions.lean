import PortChartStore
import StencilPivotWindow
import StencilPivotQueue
import FiveGraftBasis

/-! A fixed matrix slot and a logical label differ after a buffered pivot. For each ordinary even endpoint, remember both its side and its current slot. The physical exchange of dictionary columns preserves the represented original vector, including when a slot is reused. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open FiveGraftBasis (exchangeB exchangeN)
variable {D : Job F P} {t : Table} {B : List Nat} {d : Bid}

def positions (t : Table) (u : Input F P) := queueBase t u+2*(64*u.n)
def extent (t : Table) (u : Input F P) := positions t u+count u

theorem Job.extentRoom (D : Job F P) (ht : D.header=StencilPort.header t) :
    extent t D.u ≤ D.base := by
  have := D.cap
  unfold extent positions queueBase flags archive Job.base Job.N
  rw [ht]
  omega

structure Position where
  row : Bool
  slot : Nat
  deriving DecidableEq

abbrev Labels := Nat → Position

def initialLabels (_u : Input F P) (B : List Nat) : Labels :=
  fun j=>⟨decide (2*j∈B),2*j⟩

def Position.switch (p : Position) (d r : Nat) : Position :=
  if p.row then
    if p.slot=d then ⟨false,r⟩ else p
  else
    if p.slot=r then ⟨true,d⟩ else p

def switchAll (L : Labels) (d r : Nat) : Labels := fun j=>(L j).switch d r

def travel (L : Labels) : List (Nat × Nat) → Labels
  | [] => L
  | (d,r)::xs => travel (switchAll L d r) xs

def Tracks (t : Table) (u : Input F P) (L : Labels) (x : Ctrl F P) :=
  ∀ j<count u, (x.index (flags t u.n+j)≠0 ↔ (L j).row=true) ∧
    x.index (positions t u+j)=(L j).slot

def Identifies (u : Input F P) (L : Labels) (B : List Nat) :=
  ∀ j<count u, (L j).row=true ↔ 2*j∈B

def atSlot (A G : Nat → Nat → F) (p : Position) (i : Nat) :=
  if p.row then A i p.slot else G i p.slot

def Located (u : Input F P) (L : Labels) (M A G : Nat → Nat → F) :=
  ∀ j<count u, ∀ i, atSlot A G (L j) i=M i (2*j)

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {L : Labels} {A M G : Nat → Nat → F}
theorem atSlot_exchange (d r : Nat) (p : Position) (A G : Nat → Nat → F) (i : Nat) :
    atSlot (exchangeB A G d r) (exchangeN A G d r) (p.switch d r) i = atSlot A G p i := by
  obtain ⟨b,j⟩ := p
  cases b
  · by_cases e : j=r <;> simp [Position.switch,atSlot,exchangeB,exchangeN,e]
  · by_cases e : j=d <;> simp [Position.switch,atSlot,exchangeB,exchangeN,e]

theorem Identifies.initial (u : Input F P) (B : List Nat) :
    Identifies u (initialLabels u B) B := by
  intro j _
  simp [initialLabels]

theorem Tracks.tags (s : Tracks t u L x) (h : Identifies u L B) : Tagged t u B x :=
  fun i hi=>(s i hi).1.trans (h i hi)

theorem Tracks.move (s : Tracks t u L x)
    (mark : ∀ i<count u, y.index (flags t u.n+i)=x.index (flags t u.n+i))
    (slot : ∀ i<count u, y.index (positions t u+i)=x.index (positions t u+i)) :
    Tracks t u L y := by
  intro i hi
  rw [mark i hi,slot i hi]
  exact s i hi

theorem Located.initial (u : Input F P) (B : List Nat) (M : Nat → Nat → F) :
    Located u (initialLabels u B) M M M := by
  intro j _ i
  simp [atSlot,initialLabels]

theorem Located.pivot (p : Located u L M A G) (d r : Nat) :
    Located u (switchAll L d r) M (exchangeB A G d r) (exchangeN A G d r) := by
  intro j hj i
  rw [switchAll,atSlot_exchange,p j hj i]

theorem Position.involutive (p : Position) (d r : Nat) :
    (p.switch d r).switch d r=p := by
  obtain ⟨b,j⟩ := p
  cases b
  · by_cases e : j=r <;> simp [Position.switch,e]
  · by_cases e : j=d <;> simp [Position.switch,e]
end

end PortChart
