import ForestRescan

/-!
From two ordinary branches of an existing forest to the re-scan invariant.
Their terminal tight edge joins the first branch to the *reverse* of the
second.  Only the old segment price equations, old forest, and membership,
topological and disjointness information about the two branches are used.
The merged prices, signs, nonempty tags, and injectivity are derived.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute ForestTransport
variable {V K X D P : Type} {s : Forest V K D} {ls : List D}
  {axis : V → X} {A B C : D → Prop} {drop : K → Prop} {p : Option V}
  {σ : D → Int} {U : X → Bool}

namespace Segment
variable (a : Segment X ls σ A) (b : Segment X ls σ B)
  (dis : Apart a.point b.point) (ab : Apart A B)

noncomputable def bridge (ab : Apart A B) (dis : Apart a.point b.point) :=
  a.join b.reverse ab (fun i hx hy => dis i hx hy.symm)

theorem bridgePoint (x : X) :
    (a.bridge b ab dis).point x ↔ a.point x ∨ b.point x := by
  change (a.f.live x ∨ b.b.live x) ∨ (b.f.live x ∨ a.b.live x) ↔
    (a.f.live x ∨ a.b.live x) ∨ (b.f.live x ∨ b.b.live x)
  grind

theorem survivesLeft : (a.bridge b ab dis).close.live a.f.last :=
  ⟨.inl (.inl a.f.terminal),fun e =>
    a.opposed _ a.f.terminal (show a.b.live a.f.last by
      change a.f.last = a.b.last at e; rw [e]; exact a.b.terminal)⟩

theorem survivesRight : (a.bridge b ab dis).close.live b.f.last :=
  ⟨.inr (.inl b.f.terminal),fun e =>
    dis _ (.inr (show a.b.live b.f.last by
      change b.f.last = a.b.last at e; rw [e]; exact a.b.terminal)) (.inl b.f.terminal)⟩

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P}

theorem bridgePrice (ap : a.Price sc h) (bp : b.Price sc h)
    (meeting : h a.f.last + h b.f.last = 0) :
    (a.bridge b ab dis).Price sc h :=
  a.carry b.reverse ab _ ap (b.reversePrice bp) meeting
#print axioms bridgePoint
#print axioms survivesLeft
#print axioms survivesRight
#print axioms bridgePrice

end Segment

namespace Equal
variable (a : Segment X s.ls σ A) (b : Segment X s.ls σ B)
  (dis : Apart a.point b.point) (ab : Apart A B) (r : V)

/-- The LCA exit stays outside; every removed sender is on one of its
two arms. The chosen first gate is a receiver, not one of these senders. -/
structure Arms (s : Forest V K D) (axis : V → X) (drop : K → Prop) (r : V)
    (a : Segment X s.ls σ A) (b : Segment X s.ls σ B) : Prop where
  members : ∀ v, drop (s.unit v) → a.point (axis v) ∨ b.point (axis v)
  gate : ∀ v, drop (s.unit v) → axis v ≠ a.b.last
  deeper : ∀ k, drop k → s.rank (s.unit r) < s.rank k
  separate : ∀ k, ¬drop k → Apart (s.owns k) (fun i => A i ∨ B i)

abbrev edit (m : Arms s axis drop r a b) :
    Edit s axis (a.bridge b ab dis).close drop (some r) where
  retains := fun v hv => ⟨(a.bridgePoint b dis ab _).mpr (m.members v hv),m.gate v hv⟩
  disjoint := m.separate
  top := m.deeper
  roots := by intro e; contradiction
  signs := fun _ _ _ _ hx hy => Node.signs (a.bridge b ab dis).closeNormal hx hy

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {offset : P}

/-- The common-exit ordinary merge, with both branches nonempty.
This concludes Locked on the installed forest, not just on a fresh node. -/
theorem merge (m : Arms s axis drop r a b)
    (old : s.Step sc (fun v => h (axis v)) offset)
    (ap : a.Price sc h) (bp : b.Price sc h)
    (left : h (axis r) + h a.b.last = 0) (right : h (axis r) + h b.b.last = 0)
    (meeting : h a.f.last + h b.f.last = 0)
    (inside : ∀ x, a.point x ∨ b.point x → U x = true) :
    Locked (edit a b dis ab r m).install (Edit.addr axis) U a.f.last b.f.last
      (some (axis r)) sc h offset := by
  let z := a.bridge b ab dis
  have zh := a.bridgePrice b dis ab ap bp meeting
  exact Locked.install (edit a b dis ab r m) old (z.closePrice zh left right)
    (a.survivesLeft b dis ab) (a.survivesRight b dis ab) meeting
    (fun x hx => inside x ((a.bridgePoint b dis ab x).mp hx.1))
#print axioms merge

end Equal

namespace Different
variable (n : Node X s.ls C) (a : Segment X s.ls σ A)
  (ca : Apart C A) (dis : Apart n.live a.point)
  (c d : X) (hc : n.live c) (hd : n.live d) (cd : c ≠ d)

/-- A distinct-exit merge also consumes the last common unit.
It can be a source (no parent), or an ordinary positive unit.
An unmarked internal root cannot have two different exits. -/
structure Split (s : Forest V K D) (axis : V → X) (drop : K → Prop) (p : Option V)
    (n : Node X s.ls C) (a : Segment X s.ls σ A) : Prop where
  members : ∀ v, drop (s.unit v) → n.live (axis v) ∨ a.point (axis v)
  deeper : ∀ k, drop k → level s p ≤ s.rank k
  separate : ∀ k, ¬drop k → Apart (s.owns k) (fun i => C i ∨ A i)
  origin : p = none → ∃ v, drop (s.unit v) ∧ s.parent (s.unit v) = none
  normal : ∀ r, p = some r → n.Normal σ

abbrev edit (m : Split s axis drop p n a) :
    Edit s axis (n.fork a ca dis c d hc hd cd) drop p where
  retains := m.members
  disjoint := m.separate
  top := m.deeper
  roots := by
    intro root v keep hz
    obtain ⟨k,removed,hk⟩ := m.origin root
    obtain ⟨_,only⟩ := s.empty v hz
    exact keep ((only k hk) ▸ removed)
  signs := fun r hr _ _ hx hy =>
    Node.signs (n.forkNormal a ca dis c d hc hd cd (m.normal r hr)) hx hy

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {offset : P}

theorem merge (m : Split s axis drop p n a)
    (old : s.Step sc (fun v => h (axis v)) offset)
    (np : n.Price sc h (Edit.base h axis offset p)) (ap : a.Price sc h)
    (left : h c + h a.b.last = 0) (right : h d + h a.f.last = 0)
    {x y : X} (hx : n.live x ∨ a.point x) (hy : n.live y ∨ a.point y)
    (meeting : h x + h y = 0)
    (inside : ∀ z, n.live z ∨ a.point z → U z = true) :
    Locked (edit n a ca dis c d hc hd cd m).install (Edit.addr axis) U x y
      (p.map axis) sc h offset :=
  Locked.install (edit n a ca dis c d hc hd cd m) old
    (n.forkPrice a ca dis c d hc hd cd np ap left right) hx hy meeting inside
#print axioms merge

end Different
end ForestChain
