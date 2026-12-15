import ForestReindex

/-!
Recurrence theorem for the sender forest. Both the predecessor
depths and physical parent equations persist at all unchanged units,
not just on the new cut. A later common exit need not be unique and
the induction does not depend on a bound on the number of folds.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ForestChain
variable {P : Type} [IntModule P] [LE P] {s : Book P} {c : Cutout}
  {t d i j k r x y : Nat} {sc : Scalars P} {b : Units s.g Nat}
  (a : s.Plan c t d) (h : s.Catalogue sc)
namespace Plan
include a h

theorem gateOff (m : s.g.role i ≠ .plus) (outside : ¬s.activeKey c (s.g.block i)) :
    (s.fold c t d).g.role i ≠ .plus := by
  intro e
  exact outside ((((a.plus h i).mp e).resolve_right m).2.1)

theorem link (u : (s.fold c t d).At k x) (e : (s.fold c t d).prev k = some r) :
    (s.fold c t d).g.role r = .plus ∧
    (s.fold c t d).depth ((s.fold c t d).g.block r) < (s.fold c t d).depth k ∧
    (s.fold c t d).g.role ((s.fold c t d).gate k) ≠ .plus ∧
    (s.fold c t d).g.h r + (s.fold c t d).g.h ((s.fold c t d).gate k) = 0 := by
  have split := a.remains u.1 h
  rw [u.2] at split
  rcases split with rfl|out
  · have pr : s.before c = some r := (ite_eq_left rfl : (s.fold c t d).prev _ = _).symm.trans e
    obtain ⟨sr,_,lt,_,eq⟩ := a.incoming _ pr
    have m := h.candidate sr
    have depth : (s.fold c t d).depth (s.tipKey c) = s.born c := ite_eq_left rfl
    have gate : (s.fold c t d).gate (s.tipKey c) = d := ite_eq_left rfl
    rw [depth,gate,a.oldHeight m]
    refine ⟨a.retained h sr,Nat.lt_of_le_of_lt (a.below m) lt,?_,?_⟩
    · simp [fold]
    have hd : (s.fold c t d).g.h d = s.g.h (s.mouth c) := by
      simp [fold,a.free.2.2.symm]
    rw [hd,eq]
  have old := (a.atOld h out x).mp u
  have pr : s.prev k = some r := (ite_eq_right (a.away out) :
    (s.fold c t d).prev k = _).symm.trans e
  have oldLink := h.parent _ r old.1 (old.2.symm ▸ pr)
  have oldGate := h.entrance old.1 (r:=r) (old.2.symm ▸ pr)
  rw [old.2] at oldLink oldGate
  obtain ⟨sr,lt,off,eq⟩ := oldLink
  have depth : (s.fold c t d).depth k = s.depth k := ite_eq_right (a.away out)
  have gate : (s.fold c t d).gate k = s.gate k := ite_eq_right (a.away out)
  have m := h.candidate sr
  rw [depth,gate,a.oldHeight m,a.oldHeight oldGate.1]
  exact ⟨a.retained h sr,Nat.lt_of_le_of_lt (a.below m) lt,
    a.gateOff h off (by rw [oldGate.2]; exact out),eq⟩

theorem rekey {A : Nat → Prop} {n : Node Nat s.ls A} (m : s.Bundle sc c A n) :
    (s.fold c t d).Catalogue sc := by
  refine ⟨?_,fun _ _ sx => a.link h ⟨sx,rfl⟩⟩
  intro i si
  rcases a.remains si h with leader|out
  · rw [leader]
    exact a.install h m
  exact a.other h out ((a.atOld h out _).mp ⟨si,rfl⟩)

#print axioms gateOff
#print axioms link
#print axioms rekey

end Plan

include h in
theorem Catalogue.rotate (prev : b.prev = s.prev) (depth : b.depth = s.depth)
    (f : Fork b x y c) (touch : s.g.h x + s.g.h y = 0) (free : s.fresh t d) :
    (s.fold c t d).Catalogue sc := by
  obtain ⟨_,_,m⟩ := h.pack prev f touch
  exact (h.plan prev depth f free).rekey h m

#print axioms Catalogue.rotate

end ForestLine.Executable.Book
