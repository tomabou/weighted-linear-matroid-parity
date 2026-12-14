import ForestCoherent

namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityPriceRead ForestChain ForestTransport
variable {P : Type} {s : Book P} {k i x y r : Nat}
variable [IntModule P] [LE P] {sc : Scalars P}

namespace Catalogue
variable (h : s.Catalogue sc)

noncomputable def tree (h : s.Catalogue sc) : Forest s.Sender Nat Nat where
  unit i := s.g.block i.val
  rank := s.level
  parent := s.pointer
  root := by intro i p; simp [level,p]
  prior := fun _ _ p => h.beforeLevel p
  owns := s.Own
  apart := fun _ _ _ a b => Eq.trans (Eq.symm a) b
  ls := s.ls
  part := h.part
  used := fun x i ne => ⟨((h.foot x).1.used i ne).1,((h.foot x).1.used i ne).2.1⟩
  small := fun x => (h.foot x).1.small
  separate := by
    intro i j eq same
    obtain ⟨n,on,_,_,e⟩ := h.sameSlot (show s.At _ i.val from ⟨i.property,rfl⟩)
    apply Subtype.ext
    apply n.sep _ _ ((on _).mpr ⟨i.property,rfl⟩) ((on _).mpr ⟨j.property,eq.symm⟩)
    intro x
    rw [←e i rfl,←e j eq.symm,same]
  empty := by
    intro i hz
    obtain ⟨x,l⟩ := (h.foot i).1.live
    exact False.elim (l (hz x))
  agree := by
    intro i j eq pos x a b
    obtain ⟨n,on,_,normal,e⟩ := h.sameSlot (show s.At _ i.val from ⟨i.property,rfl⟩)
    have p : s.prev (s.g.block i.val) ≠ none := by
      rw [←h.pointerRead (show s.At _ i.val from ⟨i.property,rfl⟩)]
      cases q : s.pointer (s.g.block i.val) with
      | some => simp
      | none => simp [level,q] at pos
    rw [e i rfl] at a ⊢
    rw [e j eq.symm] at b ⊢
    exact ((normal p _ ((on _).mpr ⟨i.property,rfl⟩)).used x a).2.2.trans
      ((normal p _ ((on _).mpr ⟨j.property,eq.symm⟩)).used x b).2.2.symm

include h in
theorem equation : h.tree.Step sc (fun x => s.g.h x.val) s.origin.aux := by
  intro x
  have e := (h.foot x).2
  rw [←h.pointerRead (show s.At _ x.val from ⟨x.property,rfl⟩)] at e
  simp only [tree]
  cases p : s.pointer (s.g.block x.val) <;> rw [p] at e <;> exact e

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
include h
theorem uniquePair {a b c d : Nat}
    (ma : s.g.role a = .plus) (mb : s.g.role b = .plus)
    (mc : s.g.role c = .plus) (md : s.g.role d = .plus)
    (left : s.g.block a ≠ s.g.block b) (right : s.g.block c ≠ s.g.block d)
    (eq : s.g.h a + s.g.h b = s.g.h c + s.g.h d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases h.tree.unique h.equation (a:=⟨a,ma⟩) (b:=⟨b,mb⟩) (c:=⟨c,mc⟩)
    (d:=⟨d,md⟩) left right eq with ⟨l,m⟩|⟨l,m⟩
  · exact .inl ⟨congrArg Subtype.val l,congrArg Subtype.val m⟩
  exact .inr ⟨congrArg Subtype.val l,congrArg Subtype.val m⟩

theorem sameUnit {a b c d : Nat} {edge : Nat → Nat → Prop}
    (ma : s.g.role a = .plus) (mb : s.g.role b = .plus)
    (mc : s.g.role c = .plus) (md : s.g.role d = .plus)
    (left : s.g.block a ≠ s.g.block b) (right : s.g.block c = s.g.block d)
    (eq : s.g.h a + s.g.h b = s.g.h c + s.g.h d)
    (no : ∀ r, s.prev (s.g.block c) = some r →
      ∀ z, s.g.role z = .plus → s.g.block z = s.g.block c → ¬edge z r ∧ ¬edge r z) :
    ¬edge a b := by
  apply h.tree.afterMerge h.equation (x:=⟨a,ma⟩) (y:=⟨b,mb⟩)
    (u:=⟨c,mc⟩) (v:=⟨d,md⟩) (edge:=fun x y => edge x.val y.val) right _ left eq
  intro r p z g
  exact no r.val (pointerSome p).2 z.val z.property g

#print axioms equation
#print axioms uniquePair
#print axioms sameUnit

end Catalogue
end ForestLine.Executable.Book
