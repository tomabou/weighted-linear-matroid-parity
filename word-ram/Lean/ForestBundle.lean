import ForestInventoryBend

/-!
Produce the new local outlet certificate for an arbitrary chosen
common-root collision. Includes the case of a common non-source
with two exits and that of a reversed normal with many entrances.
None of the post-merge tags or prices are witnesses requested from
the caller.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
  ParitySenderTrack ForestChain ParityGrowthFork
variable {P : Type} [IntModule P] [LE P] {s : Book P} {i j x y k : Nat}
  {sc : Scalars P} {b : Units s.g Nat} {c : Cutout} {A : Nat → Prop}

structure Bundle (s : Book P) (sc : Scalars P) (c : Cutout) (A : Nat → Prop)
    (n : Node Nat s.ls A) : Prop where
  area : ∀ i, A i ↔ s.activeKey c (s.owner i)
  names : ∀ i, n.live i ↔ s.keep c i
  price : n.Price sc s.g.h (s.input (s.before c))
  normal : s.before c ≠ none → n.Normal s.sign

omit [IntModule P] [LE P] in
theorem sameExit (s : Book P) (e : c.i = c.j) :
    s.before c = some c.i ∧ (c.keys s.g.block) = s.tailKeys c := by
  simp [before,Cutout.parent,Cutout.keys,tailKeys,e]

omit [IntModule P] [LE P] in
theorem distinctExit (s : Book P) (ne : c.i ≠ c.j) :
    s.before c = s.prev (s.g.block c.i) ∧ (c.keys s.g.block) = s.g.block c.i :: s.tailKeys c ∧
    s.mouth c = s.gate (s.g.block c.i) := by
  simp [before,Cutout.parent,Cutout.keys,tailKeys,mouth,Cutout.neck,ne]

theorem Arc.collapse {a : Segment Nat s.ls s.sign A} (t : s.Arc sc c A a)
    (e : c.i = c.j) : s.Bundle sc c A a.close := by
  obtain ⟨p,q⟩ := s.sameExit e
  refine ⟨?_,?_,?_,fun _ => a.closeNormal⟩
  · intro i; rw [activeKey,q,t.area]
  · intro i
    change a.point i ∧ i ≠ a.b.last ↔ _
    rw [keep,activeKey,p,q,t.point,t.first e]
    simp [and_assoc]
  rw [p,input]
  exact a.closePrice t.price t.entry (by rw [e]; exact t.exit)

theorem Forward.named {n : Node Nat s.ls (s.Own k)} (t : s.Forward sc k n)
    (h : s.Catalogue sc) (m : s.At k x) (i : Nat) :
    n.live i ↔ s.Exposed k i ∧ (s.prev k = none ∨ i ≠ s.gate k) := by
  constructor
  · intro a
    refine ⟨(t.ports _).mpr (.inl a),?_⟩
    by_cases d : s.prev k = none
    · exact .inl d
    obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp d
    have off := (h.parent x r m.1 (m.2.symm ▸ pr)).2.2.1
    rw [m.2] at off
    exact .inr (fun eq => off (eq ▸ ((t.names _).mp a).1))
  rintro ⟨l,r⟩
  exact ((t.ports _).mp l).resolve_right (fun v => r.elim v.1 (fun ne => ne v.2))

#print axioms sameExit
#print axioms distinctExit
#print axioms Arc.collapse
#print axioms Forward.named

namespace Catalogue
variable (h : s.Catalogue sc)
include h

theorem consume {a : Segment Nat s.ls s.sign A} (f : Fork b x y c)
    (t : s.Arc sc c A a) (ne : c.i ≠ c.j) :
    ∃ B, ∃ n : Node Nat s.ls B, s.Bundle sc c B n := by
  obtain ⟨p,q,m⟩ := s.distinctExit ne
  have own : s.g.block c.i ∉ s.tailKeys c := fun e => Nat.lt_irrefl _ (f.above _ e)
  obtain ⟨n,o⟩ := h.shared (ParitySenderTrack.start f.left)
    (ParitySenderTrack.start f.right) f.share ne
  have hi : s.At (s.g.block c.i) c.i := ⟨ParitySenderTrack.start f.left,rfl⟩
  have li := (o.names c.i).mpr hi
  have lj := (o.names c.j).mpr ⟨ParitySenderTrack.start f.right,f.share.symm⟩
  have area : Apart (s.Own (s.g.block c.i)) A := by
    intro d l r
    exact own (l ▸ (t.area _).mp r)
  have dis : Apart n.live a.point := by
    intro d l r
    exact own (((o.names _).mp l).2 ▸ ((t.point _).mp r).2)
  let z := n.fork a area dis c.i c.j li lj ne
  refine ⟨_,z,?_,?_,?_,?_⟩
  · intro i
    change s.Own (s.g.block c.i) i ∨ A i ↔ _
    rw [Own,activeKey,q,List.mem_cons,t.area]
  · intro i
    change n.live i ∨ a.point i ↔ _
    rw [o.named h hi,t.point,keep,activeKey,p,q,List.mem_cons,m,Exposed]
    have non : s.g.block i ∈ s.tailKeys c → s.prev (s.g.block c.i) = none ∨
        i ≠ s.gate (s.g.block c.i) := by
      intro arm
      cases e : s.prev (s.g.block c.i) with
      | none => exact .inl rfl
      | some r =>
        refine .inr (fun bad => ?_)
        rw [bad,(h.entrance hi.1 e).2] at arm
        contradiction
    grind
  · rw [p]
    exact n.forkPrice a area dis c.i c.j li lj ne o.price t.price t.entry t.exit
  intro pr
  exact n.forkNormal a area dis c.i c.j li lj ne (o.normal (p ▸ pr))

theorem pack (prev : b.prev = s.prev) (f : Fork b x y c) (eq : s.g.h x + s.g.h y = 0) :
    ∃ A, ∃ n : Node Nat s.ls A, s.Bundle sc c A n := by
  obtain ⟨A,a,t⟩ := h.orient prev f eq
  by_cases same : c.i = c.j
  · exact ⟨_,_,t.collapse same⟩
  exact h.consume f t same

#print axioms consume
#print axioms pack

end Catalogue
end ForestLine.Executable.Book
