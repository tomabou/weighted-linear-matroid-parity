import BoardAdvance
/-!
A dormant normal unit is represented by one stem and a finite list of
eligible internal entrances. The computational update uses only this list,
the previously stored desk, and the two endpoints of the discovery.
Forward and backward activation both reuse the node price already present.
Neither the tags nor the node are needed as executable input.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityPriceRead ForestChain
variable {F P : Type} {x y k i j r : Nat}

structure Roster where
  stem : Nat
  ports : List Nat

namespace Roster
def site (p : Roster) (i : Nat) := i = p.stem ∨ i ∈ p.ports
def send (p : Roster) (y i : Nat) :=
  if y = p.stem then i ∈ p.ports else i = p.stem

instance (p : Roster) (i : Nat) : Decidable (p.site i) := by unfold site; infer_instance
instance (p : Roster) (y i : Nat) : Decidable (p.send y i) := by
  unfold send
  split <;> infer_instance

theorem visible {p : Roster} (v : p.send y i) : p.site i := by
  unfold send at v
  split at v
  · exact .inr v
  exact .inl v

end Roster

def Book.wake (s : Book P) (p : Roster) (x y : Nat) : Book P :=
  let k := s.g.block y
  {s with
    g := {s.g with role := fun i => if s.g.block i = k then (if p.send y i then .plus else .minus) else s.g.role i}
    gate := fun j => if j = k then y else s.gate j
    prev := fun j => if j = k then some x else s.prev j
    depth := fun j => if j = k then s.depth (s.g.block x) + 1 else s.depth j
    candidate := fun i => if s.g.block i = k then decide (p.site i) else s.candidate i}

namespace Desk
def wake (a : Desk F P) (p : Roster) (x y : Nat) : Desk F P :=
  {a with s := a.s.wake p x y}

variable [Field F] [IntModule P] [LE P] {sc : Scalars P} {a : Desk F P} {p : Roster}

structure Discovery (a : Desk F P) (x y : Nat) : Prop where
  send : a.s.g.role x = .plus
  idle : a.s.g.role y = .idle
  edge : Touch a.shelf.M x y
  tight : a.s.g.h x + a.s.g.h y = 0

structure Resting (a : Desk F P) (sc : Scalars P) (p : Roster) (k : Nat) : Prop where
  apart : p.stem ∉ p.ports
  active : ∃ j, j ∈ p.ports
  live : ∀ i, p.site i → i ∈ a.shelf.axes ∧ a.s.g.block i = k
  node : ∃ n : Node Nat a.s.ls (a.s.Own k),
    (∀ i, n.live i ↔ i ∈ p.ports) ∧ n.Normal a.s.sign ∧
      n.Price sc a.s.g.h (-a.s.g.h p.stem)

namespace Discovery
variable (v : a.LiveState sc) (e : a.Discovery x y)
include v e

theorem real : y ∈ a.shelf.axes := by
  rcases v.gated e.edge with l|r
  · exact List.mem_append_right _ l.2.1
  exact List.mem_append_left _ r.1

theorem separate (si : a.s.g.role i = .plus) : a.s.g.block i ≠ a.s.g.block y :=
  v.idle _ (e.real v) e.idle _ si

theorem keep (p : Roster) (si : a.s.g.role i = .plus) :
    (a.s.wake p x y).g.role i = .plus := by
  simp only [Book.wake,ite_eq_right (e.separate v si),si]

omit e v [Field F] [IntModule P] [LE P] in
theorem off (d : a.s.g.block i ≠ a.s.g.block y) :
    (a.s.wake p x y).g.role i = a.s.g.role i ∧
      (a.s.wake p x y).candidate i = a.s.candidate i ∧
      (a.s.wake p x y).prev (a.s.g.block i) = a.s.prev (a.s.g.block i) ∧
      (a.s.wake p x y).gate (a.s.g.block i) = a.s.gate (a.s.g.block i) ∧
      (a.s.wake p x y).depth (a.s.g.block i) = a.s.depth (a.s.g.block i) := by
  simp only [Book.wake,ite_eq_right d,and_self]

omit e v [Field F] [IntModule P] [LE P] in
theorem inside (d : a.s.g.block i = a.s.g.block y) :
    ((a.s.wake p x y).g.role i = .plus ↔ p.send y i) ∧
      ((a.s.wake p x y).candidate i = true ↔ p.site i) ∧
      (a.s.wake p x y).g.role i ≠ .idle := by
  simp only [Book.wake,d,↓reduceIte,decide_eq_true_eq]
  split <;> simp_all

omit e v [Field F] in
theorem outsideCard (d : k ≠ a.s.g.block y) (h : a.s.Card sc k) :
    (a.s.wake p x y).Card sc k := by
  have names (j : Nat) : (a.s.wake p x y).At k j ↔ a.s.At k j := by
    by_cases eq : a.s.g.block j = k
    · simp only [Book.At,Book.wake,eq,ite_eq_right d]
    simp only [Book.At,Book.wake,eq,and_false]
  have ports (j : Nat) : (a.s.wake p x y).Exposed k j ↔ a.s.Exposed k j := by
    by_cases eq : a.s.g.block j = k
    · simp only [Book.Exposed,Book.wake,eq,ite_eq_right d]
    simp only [Book.Exposed,Book.wake,eq,and_false]
  have prev : (a.s.wake p x y).prev k = a.s.prev k := by simp [Book.wake,d]
  have gate : (a.s.wake p x y).gate k = a.s.gate k := by simp [Book.wake,d]
  rcases h with ⟨n,b⟩|⟨z,n,b⟩
  · refine .inl ⟨n,fun i => (b.names i).trans (names i).symm,?_,?_,?_⟩
    · intro i; rw [ports,prev,gate,b.ports]
    · rw [prev]; exact b.price
    rw [prev]; exact b.normal
  refine .inr ⟨z,n,by rw [prev]; exact b.parent,fun i => (names i).trans (b.names i),
    fun i => (ports i).trans (b.ports i),b.stem,?_,b.price,b.normal⟩
  rw [gate]; exact b.entry

omit v in
theorem newCard (b : a.Resting sc p (a.s.g.block y)) (m : p.site y) :
    (a.s.wake p x y).Card sc (a.s.g.block y) := by
  obtain ⟨n,L,N,Q⟩ := b.node
  have names (j : Nat) : (a.s.wake p x y).At (a.s.g.block y) j ↔ p.send y j := by
    constructor
    · intro h; exact (inside h.2).1.mp h.1
    intro h
    have eq := (b.live j (Roster.visible h)).2
    exact ⟨(inside eq).1.mpr h,eq⟩
  have ports (j : Nat) : (a.s.wake p x y).Exposed (a.s.g.block y) j ↔ p.site j := by
    constructor
    · intro h; exact (inside h.2).2.1.mp h.1
    intro h
    have eq := (b.live j h).2
    exact ⟨(inside eq).2.1.mpr h,eq⟩
  have prev : (a.s.wake p x y).prev (a.s.g.block y) = some x := by simp [Book.wake]
  have gate : (a.s.wake p x y).gate (a.s.g.block y) = y := by simp [Book.wake]
  by_cases fw : y = p.stem
  · refine .inl ⟨n,?_,?_,?_,fun _ => N⟩
    · intro i; rw [names,Roster.send,ite_eq_left fw,L]
    · intro i; rw [ports,Roster.site,L,prev,gate,fw]; simp [or_comm]
    rw [prev]
    change n.Price sc a.s.g.h (a.s.g.h x)
    have eq : a.s.g.h x = -a.s.g.h p.stem := by have := e.tight; grind only
    rw [eq]; exact Q
  refine .inr ⟨p.stem,n,by rw [prev]; simp,?_,?_,(fun z => b.apart ((L _).mp z)),?_,Q,N⟩
  · intro i; rw [names,Roster.send,ite_eq_right fw]
  · intro i; rw [ports,Roster.site,L,or_comm]
  rw [gate,L]; exact m.resolve_left fw

end Discovery
end Desk
#print axioms Desk.Discovery.newCard
#print axioms Desk.Discovery.outsideCard
end ForestLine.Executable
