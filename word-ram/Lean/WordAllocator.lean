import WordAddresses
namespace WordOrbit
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

namespace Address
variable {top : Nat} {name : Nat→Nat} {i j : Nat}

structure Fits (x : Sheet F P) (name : Nat→Nat) (top : Nat) : Prop where
  lt : ∀ i∈axes x,name i<top
  inj : ∀i∈axes x,∀j∈axes x,name i=name j→i=j

def fresh (x y : Sheet F P) := (axes y).filter (fun i => i∉axes x)

def advance (x y : Sheet F P) (name : Nat→Nat) (top : Nat) (i : Nat) :=
  if i∈axes x then name i else top+(fresh x y).idxOf i

theorem atOld (name : Nat→Nat) (top : Nat) (y : Sheet F P) (m : i∈axes x) :
    advance x y name top i=name i := ite_eq_left m

theorem atNew (name : Nat→Nat) (top : Nat) (y : Sheet F P) (m : i∉axes x) :
    top≤advance x y name top i := by
  rw [advance,ite_eq_right m];exact Nat.le_add_right _ _

theorem idx {L : List Nat} (m : i∈L) (n : j∈L) (e : L.idxOf i=L.idxOf j) : i=j := by
  have i₁ := List.idxOf_lt_length_iff.mpr m
  have j₁ := List.idxOf_lt_length_iff.mpr n
  have a := congrArg (fun k : Nat => L[k]?) e
  simpa only [List.getElem?_eq_getElem i₁,List.getElem?_eq_getElem j₁,
    List.getElem_idxOf i₁,List.getElem_idxOf j₁,Option.some.injEq] using a

def initial (x : Sheet F P) (i : Nat) := (axes x).idxOf i
theorem start (x : Sheet F P) : Fits x (initial x) (axes x).length :=
  ⟨fun _ m=>List.idxOf_lt_length_iff.mpr m,fun _ m _ n=>idx m n⟩

theorem on (m : i∈axes y) (n : i∉axes x) : i∈fresh x y :=
  List.mem_filter.mpr ⟨m,decide_eq_true n⟩

theorem Fits.advanceTo (h : Fits x name top) (y : Sheet F P) :
    Fits y (advance x y name top) (top+(fresh x y).length) := by
  constructor
  · intro i m
    unfold advance
    split
    next n => exact Nat.lt_of_lt_of_le (h.lt i n) (Nat.le_add_right _ _)
    next n => exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr (on m n)) _
  intro i m j n e
  by_cases l : i∈axes x
  · rw [atOld _ _ _ l] at e
    by_cases r : j∈axes x
    · rw [atOld _ _ _ r] at e;exact h.inj _ l _ r e
    have := atNew name top y r
    have := h.lt _ l
    omega
  by_cases r : j∈axes x
  · rw [atOld _ _ _ r] at e
    have := atNew name top y l
    have := h.lt _ r
    omega
  simp only [advance,l,r,ite_false,Nat.add_right_inj] at e
  exact idx (on m l) (on n r) e

theorem Fits.next (h : Fits x name top) (_p : Debit a D y E b) :
    Fits y (advance x y name top) (top+(fresh x y).length) := h.advanceTo y

theorem pair (p : Debit a D y E b) : (fresh x y).length≤2 := by
  obtain ⟨i,j,new⟩ := stepAxes p
  have nd : (fresh x y).Nodup :=
    p.after.state.mounted.st.armed.ready.live.sparse.1.filter _
  apply ParityForecast.distinct_cost nd (ledger:=[i,j])
  intro k mk
  obtain ⟨m,n⟩ := List.mem_filter.mp mk
  have no : k∉axes x := _root_.of_decide_eq_true n
  have m' := new m
  simpa [no] using m'

#print axioms Fits.next
#print axioms pair
end Address
end WordOrbit
