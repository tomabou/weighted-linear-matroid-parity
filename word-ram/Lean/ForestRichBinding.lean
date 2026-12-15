import ForestDeskFork

/-!
# Every exposed receiver, not merely the chosen parent entrance

For an occupied reversed unit the other ports on the receiving side
must also have the correct integral chart price.  The equality below
is obtained from the same inactive node and the two sender readings,
without assuming that arbitrary non-sender prices are integral.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParityRoute ForestChain
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {k x z d i j : Nat} {n : Node Nat s.ls (s.Own k)}

def EntryChart (s : Book P) (sc : Scalars P) (k : Nat) (p : Piece Nat s.ls) : Prop :=
  s.Binding sc k p ∧
    ∀ j i, s.Exposed k j → s.g.role j ≠ .plus → s.g.role i = .plus →
      s.g.h i + s.g.h j = 0 →
        (if p.forward then j = p.stem else p.ports j) ∧ p.h j + s.value sc (s.g.h i) = 0

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Forward.entryChart (a : s.Forward sc k n) (h : s.Catalogue sc) (on : s.At k x)
    (blank : s.candidate d = false) : ∃ p, s.EntryChart sc k p := by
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
  refine ⟨Post.box n g off b,⟨fun _ _ m => m,?_,?_⟩,?_⟩
  · intro i m
    have v := (a.names i).mpr m
    exact Post.boxReady v (h.observer m (a.price _ v))
  · intro ne
    change g = s.gate k
    exact ite_eq_right ne
  intro j i m idle si tight
  have atGate := ((a.ports _).mp m).resolve_left (fun q => idle ((a.names _).mp q).1)
  have eq : j = g := atGate.2.trans (ite_eq_right atGate.1).symm
  obtain ⟨r,par⟩ := Option.ne_none_iff_exists'.mp atGate.1
  have prior := (h.parent _ _ on.1 (on.2.symm ▸ par)).2.2.2
  rw [on.2,←atGate.2] at prior
  have same : s.g.h i = s.g.h r := by grind only
  refine ⟨eq,?_⟩
  change (if j = g then -b else _) + _ = _
  rw [ite_eq_left eq,same]
  unfold b
  rw [par,ParityUnits.base]
  omega

theorem Backward.entryChart (a : s.Backward sc k z n) (h : s.Catalogue sc) :
    ∃ p, s.EntryChart sc k p := by
  let v := s.value sc (s.g.h z)
  let p := { Post.box n z a.stem (-v) with forward := false, gate := s.gate k }
  refine ⟨p,⟨fun _ _ m => m,?_,fun _ => rfl⟩,?_⟩
  · intro x m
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

  intro j i m idle si tight
  have sz := (a.names z).mpr rfl
  have ne : j ≠ z := fun e => idle (e.symm ▸ sz.1)
  have live := ((a.ports _).mp m).resolve_right ne
  refine ⟨live,?_⟩
  change (if j=z then - -v else code (n.tag j) s.ls + -v) + _ = 0
  rw [ite_eq_right ne]
  obtain ⟨_,prev⟩ := h.encoded si
  have cur := ParityPriceRead.add sc (a.price _ live) prev
  rw [show s.g.h j - -s.g.h z + (s.g.h i + -s.origin) = s.g.h z + -s.origin by grind] at cur
  unfold v value
  rw [ParityPriceRead.decode sc cur,ParityPriceRead.decode sc prev]
  omega

#print axioms Forward.entryChart
#print axioms Backward.entryChart

namespace Catalogue
variable (h : s.Catalogue sc) (blank : s.candidate d = false)
include h blank

theorem entryBinding (live : ∃ i, s.At k i) : ∃ p, s.EntryChart sc k p := by
  obtain ⟨x,a⟩ := live
  have atK : s.Card sc k := a.2 ▸ h.card x a.1
  rcases atK with ⟨n,m⟩|⟨z,n,m⟩
  · exact m.entryChart h a blank
  exact m.entryChart h

open Classical in
noncomputable def selectLocal (h : s.Catalogue sc) (blank : s.candidate d = false) (k : Nat) :
    Option (Piece Nat s.ls) :=
  if m : ∃ i, s.At k i then some (h.entryBinding blank m).choose else none

theorem recorded {p : Piece Nat s.ls} (e : h.selectLocal blank k = some p) :
    s.EntryChart sc k p := by
  unfold selectLocal at e
  split at e
  next m =>
    cases e
    exact (h.entryBinding blank m).choose_spec
  contradiction

noncomputable def allUnits (h : s.Catalogue sc) (blank : s.candidate d = false) :
    Units s.g Nat where
  ls := s.ls
  owner := s.owner
  depth := s.depth
  value := s.value sc
  prev := s.prev
  unit := h.selectLocal blank
  privateLine := fun _ _ e => (h.recorded blank e).1.1
  origin := d
  parent := fun x r m e => ⟨(h.parent x r m e).1,(h.parent x r m e).2.1⟩
  ready := by
    intro x m
    have alive : ∃ i, s.At (s.g.block x) i := ⟨x,m,rfl⟩
    rw [selectLocal,dite_eq_left alive]
    exact (h.entryBinding blank alive).choose_spec.1.2.1 x ⟨m,rfl⟩

theorem enterAt {p : Piece Nat s.ls} (e : (h.allUnits blank).unit k = some p)
    (nz : s.prev k ≠ none) : enter p = s.gate k :=
  (h.recorded blank e).1.2.2 nz

#print axioms entryBinding
#print axioms recorded
#print axioms enterAt

end Catalogue
end ForestLine.Executable.Book
