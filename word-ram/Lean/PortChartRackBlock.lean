import PortChartRackHead

/-! One executable block label per axis: a real pair keeps its numerical index while a normal belongs to its maximal key, with its unique outer bud. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

def block (u : Input F P) (w : Books P) (i : Nat) : Nat :=
  match headKey w i with
  | some k => grand u + k
  | none => i/2

def marker (u : Input F P) (w : Books P) (j : Nat) : Option Nat :=
  let k := j-grand u
  if grand u ≤ j ∧ headKey w (bud w k)=some k then some (bud w k) else none

variable (v : Vault sc u g w)
include v

theorem gateSide (m : k∈w.cs) :
    cabin w k (w.link k).1=true ∧ cabin w k (w.link k).2=true := by
  have ne := (v.own _ m _ m).mpr rfl
  rw [cabin_iff,cabin_iff]
  unfold bud
  split <;> grind

theorem gateTop (m : k∈w.cs) :
    ∃ l, headKey w (w.link k).1=some l ∧ headKey w (w.link k).2=some l ∧ Top w l := by
  have p := gateSide v m
  obtain ⟨l,e,_⟩ := ownerOf v m p.1
  exact ⟨l,e,(together v m p.2 p.1).trans e,topAt v e⟩

theorem freeReal (on : i∈g.axes) (free : headKey w i=none) : i∈ends (graph u) := by
  have axis := v.layout.order.subset on
  rcases List.mem_append.mp axis with old|new
  · exact v.grounded.part.mem_iff.mpr old
  have hit := (split_dummy w.ds).mem_iff.mpr new
  simp only [dr,dc,Books.ds,List.mem_append,List.mem_map] at hit
  rcases hit with ⟨_,⟨l,m,rfl⟩,rfl⟩|⟨_,⟨l,m,rfl⟩,rfl⟩
  · exact False.elim (List.find?_eq_none.mp free _ m (gateSide v m).1)
  exact False.elim (List.find?_eq_none.mp free _ m (gateSide v m).2)

theorem realGate {e : Nat × Nat} (he : e∈graph u) :
    headKey w e.1=headKey w e.2 := by
  have halves := bothEnds he
  have same (k : Nat) (m : k∈w.cs) : cabin w k e.1=true ↔ cabin w k e.2=true := by
    rw [cabin_iff,cabin_iff,or_iff_left (budNotReal v m halves.1),
      or_iff_left (budNotReal v m halves.2),v.real k m e he]
  cases eq : headKey w e.1 with
  | some k =>
    obtain ⟨top,inK⟩ := (headKey_iff v).mp eq
    exact ((headKey_iff v).mpr ⟨top,(same _ top.1).mp inK⟩).symm
  | none =>
    symm
    exact List.find?_eq_none.mpr fun k m hit => List.find?_eq_none.mp eq k m ((same k m).mpr hit)

theorem sameBlock (m : k∈w.cs) (on : cabin w k i=true) (same : cabin w k j=true) :
    block u w i=block u w j := by
  obtain ⟨l,p,_⟩ := ownerOf v m on
  rw [block,block,together v m same on,p]

theorem markerTop (top : Top w k) :
    marker u w (grand u + k)=some (bud w k) := by
  have key := (headKey_iff v (i:=bud w k)).mpr ⟨top,cabin_iff.mpr (.inr rfl)⟩
  simp only [marker,Nat.add_sub_cancel_left,key,and_true,Nat.le_add_right,ite_true]

theorem markerAt (on : marker u w j=some i) :
    ∃ k, Top w k ∧ j=grand u+k ∧ i=bud w k := by
  simp only [marker] at on
  split at on
  next h =>
    exact ⟨_,topAt v h.2,by omega,(Option.some.inj on).symm⟩
  contradiction

theorem assigned (on : headKey w i=some k) : marker u w (block u w i)=some (bud w k) := by
  rw [block,on]
  exact markerTop v (topAt v on)

variable (even : u.m%2=0)
include even

theorem freeBound (on : i∈g.axes) (no : headKey w i=none) : i/2<grand u := by
  have real := freeReal v on no
  rw [graph,fullLabels u even,List.mem_range] at real
  have := totalColumns u even
  omega

theorem rootBlock {e : Nat × Nat} (he : e∈graph u) : block u w e.1 = block u w e.2 := by
  have same : e.1/2=e.2/2 := by
    obtain ⟨j,rfl⟩ := PortPivot.aligned even e he
    change 2*j/2=(2*j+1)/2
    omega
  rw [block,block,realGate v he,same]

theorem blockAt (on : i∈g.axes) : block u w i=grand u+k ↔ headKey w i=some k := by
  unfold block
  cases eq : headKey w i with
  | none =>
    have h := freeBound v even on eq
    change i/2=grand u+k ↔ none=some k
    constructor
    · intro ne;omega
    intro bad;contradiction
  | some l => simp

theorem uncovered (on : i∈g.axes) : marker u w (block u w i)=none ↔ headKey w i=none := by
  cases eq : headKey w i with
  | none =>
    have off := freeBound v even on eq
    simp only [block,eq,marker,Nat.not_le_of_gt off,false_and,ite_false]
  | some l => rw [assigned v eq];simp

#print axioms freeReal
#print axioms gateTop
#print axioms markerAt
#print axioms uncovered
end Reopen
end Exit
end PortChart

