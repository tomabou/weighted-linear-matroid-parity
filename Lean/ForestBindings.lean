import ForestObserverStep

/-! A catalogue recovers all data required by the established
active-unit layer: the integer observer, gate, arity, oriented
digits, parent depths and price balance at every active key. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParityRoute ForestChain
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {k x z d : Nat} {n : Node Nat s.ls (s.Own k)}

def Binding (s : Book P) (sc : Scalars P) (k : Nat) (p : Piece Nat s.ls) :=
  (∀ i ∈ s.ls, p.area i → s.owner i = k) ∧
    (∀ x, s.At k x → Sends p x ∧ s.value sc (s.g.h x) = p.h x ∧
      p.h (enter p) + ParityUnits.base s.g (s.value sc) (s.prev k) = 0) ∧
    (s.prev k ≠ none → enter p = s.gate k)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Forward.bound (a : s.Forward sc k n) (h : s.Catalogue sc) (on : s.At k x)
    (blank : s.candidate d = false) : ∃ p, s.Binding sc k p := by
  let g := if s.prev k = none then d else s.gate k
  have off : ¬n.live g := by
    intro v
    have one := ((a.names g).mp v).1
    unfold g at one
    split at one
    · exact Bool.false_ne_true (blank.symm.trans (h.candidate one))
    next ne =>
      obtain ⟨r,e⟩ := Option.ne_none_iff_exists'.mp ne
      have m := (h.parent x r on.1 (on.2.symm ▸ e)).2.2.1
      rw [on.2] at m
      contradiction
  let b := ParityUnits.base s.g (s.value sc) (s.prev k)
  refine ⟨Post.box n g off b,fun _ _ m => m,?_,?_⟩
  · intro i m
    have v := (a.names i).mpr m
    exact Post.boxReady v (h.observer m (a.price _ v))
  intro ne
  change g = s.gate k
  exact ite_eq_right ne

theorem Backward.bound (a : s.Backward sc k z n) (h : s.Catalogue sc) :
    ∃ p, s.Binding sc k p := by
  let v := s.value sc (s.g.h z)
  let p := { Post.box n z a.stem (-v) with forward := false, gate := s.gate k }
  refine ⟨p,fun _ _ m => m,?_,fun _ => rfl⟩
  intro x m
  obtain rfl := (a.names _).mp m
  have l := h.observer m (a.charge h)
  have ne : s.gate k ≠ x := fun eq => a.stem (eq ▸ a.entry)
  have send : Sends p x := ⟨rfl,a.entry⟩
  refine ⟨send,?_,?_⟩
  · change _ = (if x=x then - -v else _)
    rw [ite_eq_left rfl]
    unfold v
    omega
  change (if s.gate k = x then - -v else code (n.tag (s.gate k)) s.ls + -v) + _ = 0
  rw [ite_eq_right ne]
  unfold v
  omega

#print axioms Forward.bound
#print axioms Backward.bound

namespace Catalogue
variable (h : s.Catalogue sc) (blank : s.candidate d = false)
include h blank

theorem binding (live : ∃ i, s.At k i) : ∃ p, s.Binding sc k p := by
  obtain ⟨x,a⟩ := live
  have atK : s.Card sc k := a.2 ▸ h.card x a.1
  rcases atK with ⟨n,m⟩|⟨z,n,m⟩
  · exact m.bound h a blank
  exact m.bound h

open Classical in
noncomputable def choose (h : s.Catalogue sc) (blank : s.candidate d = false) (k : Nat) :
    Option (Piece Nat s.ls) :=
  if m : ∃ i, s.At k i then some (h.binding blank m).choose else none

theorem chosen {p : Piece Nat s.ls} (e : h.choose blank k = some p) :
    s.Binding sc k p := by
  unfold choose at e
  split at e
  next m =>
    cases e
    exact (h.binding blank m).choose_spec
  contradiction

noncomputable def units (h : s.Catalogue sc) (blank : s.candidate d = false) :
    Units s.g Nat where
  ls := s.ls
  owner := s.owner
  depth := s.depth
  value := s.value sc
  prev := s.prev
  unit := h.choose blank
  privateLine := fun _ _ e => (h.chosen blank e).1
  origin := d
  parent := fun x r m e => ⟨(h.parent x r m e).1,(h.parent x r m e).2.1⟩
  ready := by
    intro x m
    have alive : ∃ i, s.At (s.g.block x) i := ⟨x,m,rfl⟩
    rw [choose,dite_eq_left alive]
    exact (h.binding blank alive).choose_spec.2.1 x ⟨m,rfl⟩

theorem listed {p : Piece Nat s.ls} (e : (h.units blank).unit k = some p)
    (nz : s.prev k ≠ none) : enter p = s.gate k :=
  (h.chosen blank e).2.2 nz

#print axioms binding
#print axioms chosen
#print axioms listed

end Catalogue
end ForestLine.Executable.Book
