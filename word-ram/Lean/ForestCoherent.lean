import ForestBindings

/-! Construct the global signed path forest of an arbitrary catalogue
without any assumption of positive orientation at the old units. Each
reversed unit contributes exactly the entered tag of its dormant card. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityPriceRead ForestChain ForestTransport
variable {P : Type} {s : Book P} {k i x y r : Nat}
abbrev Sender (s : Book P) := {i : Nat // s.g.role i = .plus}

open Classical in
noncomputable def pointer (s : Book P) (k : Nat) : Option s.Sender :=
  if ∃ i, s.At k i then
    (s.prev k).bind fun r =>
      if m : s.g.role r = .plus then some ⟨r,m⟩ else none
  else none

noncomputable def level (s : Book P) (k : Nat) :=
  if (s.pointer k).isSome then s.depth k + 1 else 0

theorem pointerSome {a : s.Sender} (e : s.pointer k = some a) :
    (∃ i, s.At k i) ∧ s.prev k = some a.val := by
  unfold pointer at e
  split at e
  next live =>
    refine ⟨live,?_⟩
    cases pr : s.prev k with
    | none => rw [pr] at e; contradiction
    | some r =>
      rw [pr] at e
      simp only [Option.bind_some] at e
      split at e
      next m => cases e; rfl
      contradiction
  contradiction

variable [IntModule P] [LE P] {sc : Scalars P}
#print axioms pointerSome

namespace Catalogue
variable (h : s.Catalogue sc)
include h

theorem pointerRead (on : s.At k i) :
    (s.pointer k).map Subtype.val = s.prev k := by
  rw [pointer,ite_eq_left (show ∃ j, s.At k j from ⟨i,on⟩)]
  cases e : s.prev k with
  | none => rfl
  | some r =>
    have m := (h.parent i r on.1 (on.2.symm ▸ e)).1
    simp only [Option.bind_some,dite_eq_left m,Option.map_some]

theorem beforeLevel {a : s.Sender} (e : s.pointer k = some a) :
    s.level (s.g.block a.val) < s.level k := by
  obtain ⟨⟨x,on⟩,p⟩ := pointerSome e
  have l := (h.parent x a.val on.1 (on.2.symm ▸ p)).2.1
  rw [on.2] at l
  simp only [level,e,Option.isSome_some,ite_true]
  split <;> omega

theorem oriented (alive : ∃ i, s.At k i) :
    ∃ n : Node Nat s.ls (s.Own k),
      (∀ i, n.live i ↔ s.At k i) ∧ n.Price sc s.g.h (s.input (s.prev k)) ∧
       (s.prev k ≠ none → n.Normal s.sign) := by
  obtain ⟨i,on⟩ := alive
  have p : s.Card sc k := on.2 ▸ h.card i on.1
  rcases p with ⟨n,w⟩|⟨z,n,w⟩
  · exact ⟨n,w.names,w.price,w.normal⟩
  let m : Node Nat s.ls (s.Own k) :=
    ⟨fun j => j = z,fun _ => n.tag (s.gate k),fun _ _ => n.good _ w.entry,
      fun _ _ a b _ => a.trans b.symm⟩
  refine ⟨m,fun j => (w.names j).symm,?_,fun _ _ _ => w.normal _ w.entry⟩
  rintro j (rfl : j = z)
  exact w.charge h

omit h in
open Classical in
noncomputable def slot (h : s.Catalogue sc) (k : Nat) : Option (Node Nat s.ls (s.Own k)) :=
  if e : ∃ i, s.At k i then some (h.oriented e).choose else none

omit h in
noncomputable def part (h : s.Catalogue sc) (x : s.Sender) : Nat → Int :=
  ((h.slot (s.g.block x.val)).map fun n => n.tag x.val).getD (fun _ => 0)

theorem sameSlot (m : s.At k x) :
    ∃ n : Node Nat s.ls (s.Own k),
      (∀ i, n.live i ↔ s.At k i) ∧ n.Price sc s.g.h (s.input (s.prev k)) ∧
       (s.prev k ≠ none → n.Normal s.sign) ∧
       ∀ i : s.Sender, s.g.block i.val = k → h.part i = n.tag i.val := by
  have e : ∃ j, s.At k j := ⟨x,m⟩
  obtain ⟨a,b,c⟩ := (h.oriented e).choose_spec
  refine ⟨_,a,b,c,?_⟩
  intro i p
  subst k
  rw [part,slot,dite_eq_left e]; rfl

theorem foot (i : s.Sender) :
    Foot s.ls (s.Own (s.g.block i.val)) (h.part i) ∧
    Enc sc (s.g.h i.val - s.input (s.prev (s.g.block i.val)))
      (ParityRoute.code (h.part i) s.ls) := by
  have m : s.At (s.g.block i.val) i.val := ⟨i.property,rfl⟩
  obtain ⟨n,names,price,_,eq⟩ := h.sameSlot m
  rw [eq i rfl]
  exact ⟨n.good _ ((names _).mpr m),price _ ((names _).mpr m)⟩

#print axioms pointerRead
#print axioms beforeLevel
#print axioms oriented
#print axioms sameSlot
#print axioms foot

end Catalogue
end ForestLine.Executable.Book
