import ForestTransitions

/-!
A phase-local inventory consisting entirely of array fields. Its
certificates are about *individual old units*. Forward and reversed
normal units are distinguished: in the latter case a whole family
of eligible entrances, rather than just the chosen one, is stored.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGuard ParityUnits
  ParitySenderTrack ForestChain
variable {P : Type}

structure Book (P : Type) where
  g : Frame Nat Nat (Lex P)
  ls : List Nat
  sign : Nat → Int
  owner : Nat → Nat
  prev : Nat → Option Nat
  depth : Nat → Nat
  gate : Nat → Nat
  candidate : Nat → Bool
  origin : Lex P

namespace Book
variable {s : Book P} {i j k x y r : Nat}

def Own (s : Book P) (k i : Nat) := s.owner i = k
def At (s : Book P) (k i : Nat) := s.g.role i = .plus ∧ s.g.block i = k
def Exposed (s : Book P) (k i : Nat) := s.candidate i = true ∧ s.g.block i = k
def input (s : Book P) (a : Option Nat) : Lex P :=
  match a with
  | none => s.origin
  | some i => s.g.h i

variable [IntModule P] [LE P] {sc : Scalars P}

structure Forward (s : Book P) (sc : Scalars P) (k : Nat)
    (n : Node Nat s.ls (s.Own k)) : Prop where
  names : ∀ i, n.live i ↔ s.At k i
  ports : ∀ i, s.Exposed k i ↔ n.live i ∨ (s.prev k ≠ none ∧ i = s.gate k)
  price : n.Price sc s.g.h (s.input (s.prev k))
  normal : s.prev k ≠ none → n.Normal s.sign

structure Backward (s : Book P) (sc : Scalars P) (k z : Nat)
    (n : Node Nat s.ls (s.Own k)) : Prop where
  parent : s.prev k ≠ none
  names : ∀ i, s.At k i ↔ i = z
  ports : ∀ i, s.Exposed k i ↔ n.live i ∨ i = z
  stem : ¬n.live z
  entry : n.live (s.gate k)
  price : n.Price sc s.g.h (-s.g.h z)
  normal : n.Normal s.sign

def Card (s : Book P) (sc : Scalars P) (k : Nat) :=
  (∃ n, Forward s sc k n) ∨ (∃ z n, Backward s sc k z n)

structure Catalogue (s : Book P) (sc : Scalars P) : Prop where
  card : ∀ x, s.g.role x = .plus → s.Card sc (s.g.block x)
  parent : ∀ x r, s.g.role x = .plus → s.prev (s.g.block x) = some r →
    s.g.role r = .plus ∧ s.depth (s.g.block r) < s.depth (s.g.block x) ∧
    s.g.role (s.gate (s.g.block x)) ≠ .plus ∧
    s.g.h r + s.g.h (s.gate (s.g.block x)) = 0

namespace Catalogue
variable (h : s.Catalogue sc)
include h

theorem candidate (m : s.g.role x = .plus) : s.candidate x = true := by
  rcases h.card _ m with ⟨n,a⟩|⟨z,n,a⟩
  · exact ((a.ports _).mpr (.inl ((a.names _).mpr ⟨m,rfl⟩))).1
  exact ((a.ports _).mpr (.inr ((a.names _).mp ⟨m,rfl⟩))).1

theorem entrance (m : s.g.role x = .plus) (pr : s.prev (s.g.block x) = some r) :
    s.Exposed (s.g.block x) (s.gate (s.g.block x)) := by
  rcases h.card _ m with ⟨n,a⟩|⟨z,n,a⟩
  · exact (a.ports _).mpr (.inr ⟨by simp [pr],rfl⟩)
  exact (a.ports _).mpr (.inl a.entry)

theorem shared (mi : s.g.role i = .plus) (mj : s.g.role j = .plus)
    (eq : s.g.block i = s.g.block j) (ne : i ≠ j) :
    ∃ n, Forward s sc (s.g.block i) n := by
  rcases h.card _ mi with m|⟨z,n,a⟩
  · exact m
  exact False.elim (ne (((a.names i).mp ⟨mi,rfl⟩).trans ((a.names j).mp ⟨mj,eq.symm⟩).symm))

theorem traversal (m : s.g.role x = .plus) (pr : s.prev (s.g.block x) = some r) :
    ∃ a : Segment Nat s.ls s.sign (s.Own (s.g.block x)),
      a.Price sc s.g.h ∧ a.f.last = x ∧ a.b.last = s.gate (s.g.block x) ∧
      ∀ j, a.point j ↔ s.Exposed (s.g.block x) j := by
  obtain ⟨_,_,off,eq⟩ := h.parent _ _ m pr
  rcases h.card _ m with ⟨n,a⟩|⟨z,n,a⟩
  · have enter : ¬n.live (s.gate (s.g.block x)) := fun v => off ((a.names _).mp v).1
    have normal := a.normal (by simp [pr])
    have leave := (a.names x).mpr ⟨m,rfl⟩
    have pay := a.price
    rw [pr,input,show s.g.h r = -s.g.h (s.gate (s.g.block x)) by grind] at pay
    refine ⟨n.pass normal _ _ enter leave,n.passPrice _ _ _ _ _ pay,rfl,rfl,?_⟩
    intro j
    rw [a.ports,pr]
    change n.live j ∨ j = s.gate (s.g.block x) ↔ _
    simp
  have e := (a.names x).mp ⟨m,rfl⟩
  let v := n.pass a.normal z _ a.stem a.entry
  refine ⟨v.reverse,v.reversePrice (n.passPrice _ _ _ _ _ a.price),e.symm,rfl,?_⟩
  intro j
  rw [a.ports]
  exact or_comm

#print axioms candidate
#print axioms entrance
#print axioms shared
#print axioms traversal

end Catalogue
end Book
end ForestLine.Executable
