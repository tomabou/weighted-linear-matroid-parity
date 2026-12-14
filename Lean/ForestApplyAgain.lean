import ForestClip
import ForestSelectAgain

/-! A second genuine physical merge, applied to the raw ticket.
Neither the outgoing support nor the projected matrix nor the
parent-erasure rule is an assumption. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParityLayout
variable {F P : Type} {u : Input F P}

namespace Executable.Ticket
variable [Field F] [DecidableEq F] (e : Ticket F P) (u : Input F P)

def shelf : Shelf F :=
  let c := select u e.z
  ⟨e.t.B,e.t.N,dr (c.slots u e.t),dc (c.slots u e.t),
    c.table u e.t e.z,c.inverse u e.t e.z⟩

variable [IntModule P] [DecidableEq P]

def splice : Clip :=
  let c := select u e.z
  (e.branches u).clip (c.blockAt u) (c.prev u e.t e.b.state)
    (c.receiver u) (tip u + 2) (bud u + 2)

def again := (e.shelf u).applyClip (e.splice u)
end Executable.Ticket

namespace Executive.Packet
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i r : Nat}

theorem shelfRead : k.raw.shelf u = Shelf.fromPanel k.p := by
  simp only [Ticket.shelf,k.read.slots,k.read.table]
  rfl

theorem freeNames :
    (Shelf.fromPanel k.p).Fresh ((k.raw.branches u).atPanel k.p (tip u+2) (bud u+2)) := by
  change (tip u + 2 ∉ ParityExplore.axis k.p) ∧ (bud u + 2 ∉ ParityExplore.axis k.p) ∧
    tip u + 2 ≠ bud u + 2
  have off (i : Nat) (m : i ∈ ParityExplore.axis k.p) : i / 2 ≤ slot u := k.bound m
  refine ⟨fun m => ?_,fun m => ?_,?_⟩
  · have h := off _ m
    unfold tip slot at h; omega
  · have h := off _ m
    unfold bud tip slot at h; omega
  unfold bud; omega

theorem spliceRead : k.raw.splice u = (k.raw.branches u).atPanel k.p (tip u+2) (bud u+2) := rfl

theorem againRead : k.raw.again u =
    (Shelf.fromPanel k.p).applyClip ((k.raw.branches u).atPanel k.p (tip u+2) (bud u+2)) := by
  rw [Ticket.again,k.shelfRead,k.spliceRead]

theorem rebuilt :
    (k.raw.again u).Represents u ∧ (k.raw.again u).Sparse ∧
    (k.raw.again u).B = k.p.B ∧ (k.raw.again u).N = k.p.N ∧
    (k.raw.again u).D.length = k.p.U.length + (k.raw.splice u).stem.toList.length ∧
    (k.raw.again u).E.length = k.p.W.length + (k.raw.splice u).stem.toList.length := by
  rw [k.againRead,k.spliceRead]
  obtain ⟨v,a⟩ := Shelf.valid k.valid
  have fr := k.freeNames
  exact ⟨Shelf.represent v fr,Shelf.sparse a fr,(Shelf.basis _ _).1,(Shelf.basis _ _).2,
    (Shelf.sizes _ _).1,(Shelf.sizes _ _).2⟩

theorem noParentContact (same : k.raw.together u = true)
    (e : (k.raw.splice u).stem = some r) (m : i ∈ ParityExplore.axis k.p)
    (inside : k.p.g.block i ∈ k.raw.groups u) : ¬Touch (k.raw.again u).M r i := by
  rw [k.againRead]
  exact (k.fork same).erases k.valid k.freeNames e m inside

theorem immediateGone (same : k.raw.together u = true)
    (one : k.raw.immediate u = true) :
    ¬Touch (k.raw.again u).M k.raw.orientation.1 k.raw.orientation.2 := by
  rw [k.againRead]
  exact (k.fork same).immediate k.valid k.freeNames
    (ParitySenderScan.found k.p.atlas k.p.dual (dis k.valid) k.ordered).2.1
    (of_decide_eq_true one)

#print axioms shelfRead
#print axioms freeNames
#print axioms spliceRead
#print axioms againRead
#print axioms rebuilt
#print axioms noParentContact
#print axioms immediateGone

end Executive.Packet
end ForestLine
