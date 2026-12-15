import ForestRotate

/-! Recover the integer observer and its common translation *from*
the updated cards, including the unique active output of each
reversed unit. Neither integrality of arbitrary prices nor a
discrete bound on the current dual step is required. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParityRoute
  ForestChain ParityPriceRead
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {i j k r x y : Nat} {n : Node Nat s.ls (s.Own k)}

theorem Backward.charge (v : s.Backward sc k x n)
    (u : s.Catalogue sc) :
    Enc sc (s.g.h x - s.input (s.prev k)) (code (n.tag (s.gate k)) s.ls) := by
  have e := v.price _ v.entry
  obtain ⟨p,pr⟩ := Option.ne_none_iff_exists'.mp v.parent
  have on := (v.names x).mpr rfl
  have l := (u.parent _ p on.1 (on.2.symm ▸ pr)).2.2.2
  rw [on.2] at l
  rw [pr,input,show s.g.h x - s.g.h p = s.g.h (s.gate k) - -s.g.h x by grind]
  exact e

noncomputable def value (s : Book P) (sc : Scalars P) (x : Lex P) :=
  ParityPriceRead.read sc (x + -s.origin)
noncomputable def shift (s : Book P) (sc : Scalars P) :=
  ParityPriceRead.read sc (-s.origin + -s.origin)

#print axioms Backward.charge

namespace Catalogue
variable (h : s.Catalogue sc)
include h

theorem localEnc (sx : s.g.role x = .plus) :
    ∃ n, Enc sc (s.g.h x - s.input (s.prev (s.g.block x))) n := by
  rcases h.card _ sx with ⟨_,a⟩|⟨z,_,a⟩
  · exact ⟨_,a.price x ((a.names x).mpr ⟨sx,rfl⟩)⟩
  have e := (a.names x).mp ⟨sx,rfl⟩
  subst z
  exact ⟨_,a.charge h⟩

theorem encoded (sx : s.g.role x = .plus) :
    ∃ n, Enc sc (s.g.h x + -s.origin) n := by
  suffices ∀ t i, s.depth (s.g.block i) < t → s.g.role i = .plus →
      ∃ n, Enc sc (s.g.h i + -s.origin) n from this _ x (Nat.lt_succ_self _) sx
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro i lt m
    obtain ⟨d,p⟩ := h.localEnc m
    cases e : s.prev (s.g.block i) with
    | none =>
      rw [e,input] at p
      exact ⟨d,by rw [show s.g.h i + -s.origin = s.g.h i - s.origin by grind]; exact p⟩
    | some r =>
      obtain ⟨sr,l,_⟩ := h.parent i r m e
      obtain ⟨b,bh⟩ := ih r (by omega) sr
      rw [e,input] at p
      have sum := ParityPriceRead.add sc p bh
      rw [show s.g.h i - s.g.h r + (s.g.h r + -s.origin) =
        s.g.h i + -s.origin by grind] at sum
      exact ⟨_,sum⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem tight (sx : s.g.role x = .plus) (sy : s.g.role y = .plus)
    (eq : s.g.h x + s.g.h y = 0) :
    s.value sc (s.g.h x) + s.value sc (s.g.h y) = s.shift sc := by
  obtain ⟨_,a⟩ := h.encoded sx
  obtain ⟨_,b⟩ := h.encoded sy
  exact ParityPriceRead.shift sc a b eq

theorem observer (sx : s.At k x) {d : Int} (e : Enc sc (s.g.h x - s.input (s.prev k)) d) :
    s.value sc (s.g.h x) = d + ParityUnits.base s.g (s.value sc) (s.prev k) := by
  cases p : s.prev k with
  | none =>
    rw [p,input] at e
    rw [ParityUnits.base,Int.add_zero,value,show s.g.h x + -s.origin =
      s.g.h x - s.origin by grind,ParityPriceRead.decode sc e]
  | some r =>
    obtain ⟨_,b⟩ := h.encoded (h.parent x r sx.1 (sx.2.symm ▸ p)).1
    rw [p,input] at e
    have c := ParityPriceRead.add sc e b
    rw [show s.g.h x - s.g.h r + (s.g.h r + -s.origin) = s.g.h x + -s.origin by grind] at c
    rw [ParityUnits.base,value,value,ParityPriceRead.decode sc c,ParityPriceRead.decode sc b]

#print axioms localEnc
#print axioms encoded
#print axioms tight
#print axioms observer

end Catalogue
end ForestLine.Executable.Book
