import ForestBundle

/-!
Execute one arbitrary contraction on the whole parent dictionary.
The new leader is an old key, so no extra owner or candidate labels
are needed. The abstract outlet certificates are not inputs.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits

variable {P : Type} {s : Book P} {c : Cutout} {t d i j k r : Nat}

def born (s : Book P) (c : Cutout) := c.height s.g.block s.depth

def fresh (s : Book P) (t d : Nat) :=
  s.candidate t = false ∧ s.candidate d = false ∧ t ≠ d

def kept (s : Book P) (c : Cutout) (x : Nat) :=
  if s.activeKey c (s.g.block x) then decide (s.keep c x) else s.candidate x

def fold (s : Book P) [IntModule P] [LE P] (c : Cutout) (t d : Nat) : Book P where
  g := {
    block := fun x => if x = t ∨ x = d then s.tipKey c else c.fuse s.g.block x
    h := fun x => if x = t then -s.g.h (s.mouth c)
      else if x = d then s.g.h (s.mouth c) else s.g.h x
    pos := fun x => if x = t then s.g.pos ((s.before c).getD 0)
      else if x = d then !(s.g.pos ((s.before c).getD 0)) else s.g.pos x
    role := fun x => if x = t ∨ x = d then .minus
      else if s.activeKey c (s.g.block x) then
        if s.keep c x then .plus else .minus
      else s.g.role x }
  ls := s.ls
  sign := s.sign
  owner := fun i => if s.activeKey c (s.owner i) then s.tipKey c else s.owner i
  prev := fun k => if k = s.tipKey c then s.before c else s.prev k
  gate := fun k => if k = s.tipKey c then d else s.gate k
  depth := fun k => if k = s.tipKey c then s.born c else s.depth k
  candidate := fun x => if x = d then (s.before c).isSome else s.kept c x
  origin := s.origin

variable [IntModule P] [LE P] {sc : Scalars P} {b : Units s.g Nat} {x y : Nat}

structure Plan (s : Book P) (c : Cutout) (t d : Nat) : Prop where
  free : s.fresh t d
  tip : s.activeKey c (s.tipKey c)
  lower : ∀ k, s.activeKey c k → s.born c ≤ s.depth k
  incoming : ∀ r, s.before c = some r →
    s.g.role r = .plus ∧ ¬s.activeKey c (s.g.block r) ∧
    s.depth (s.g.block r) < s.born c ∧
    s.g.role (s.mouth c) ≠ .plus ∧ s.g.h r + s.g.h (s.mouth c) = 0

theorem Catalogue.plan (h : s.Catalogue sc) (prev : b.prev = s.prev)
    (depth : b.depth = s.depth) (f : Fork b x y c) (free : s.fresh t d) :
    s.Plan c t d := by
  refine ⟨free,f.leader,?_,?_⟩
  · intro k m
    have a := f.upper m
    rw [depth] at a
    exact a
  intro r e
  have parent : c.parent s.g.block b.prev = some r := by rw [prev]; exact e
  obtain ⟨sr,a,out⟩ := f.incoming parent
  rw [depth] at a
  have w := f.root.2.2.trans parent
  rw [prev] at w
  exact ⟨sr,out,a,(h.parent _ _ f.root.1 w).2.2⟩

#print axioms Catalogue.plan

namespace Plan
variable (a : s.Plan c t d)
include a

omit [LE P] in
theorem off (m : s.candidate i = true) : i ≠ t ∧ i ≠ d :=
  ⟨fun e => Bool.false_ne_true (a.free.1.symm.trans (e ▸ m)),
   fun e => Bool.false_ne_true (a.free.2.1.symm.trans (e ▸ m))⟩

theorem oldHeight (m : s.candidate i = true) : (s.fold c t d).g.h i = s.g.h i := by
  simp only [fold,ite_eq_right (a.off m).1,ite_eq_right (a.off m).2]

theorem oldKey (m : s.candidate i = true) :
    (s.fold c t d).g.block i = c.fuse s.g.block i := by
  simp only [fold,ite_eq_right (show ¬(i=t ∨ i=d) from _root_.not_or.mpr (a.off m))]

theorem oldSide (m : s.candidate i = true) : (s.fold c t d).g.pos i = s.g.pos i := by
  simp only [fold,ite_eq_right (a.off m).1,ite_eq_right (a.off m).2]

theorem keptPlus (h : s.Catalogue sc) (m : s.g.role i = .plus)
    (k : s.activeKey c (s.g.block i)) : s.keep c i := by
  refine ⟨h.candidate m,k,?_⟩
  cases p : s.before c with
  | none => exact .inl rfl
  | some r => exact .inr (fun e => (a.incoming r p).2.2.2.1 (e ▸ m))

theorem plus (h : s.Catalogue sc) (i : Nat) :
    (s.fold c t d).g.role i = .plus ↔ s.keep c i ∨ s.g.role i = .plus := by
  change (if i=t ∨ i=d then Role.minus else if s.activeKey c (s.g.block i) then
    if s.keep c i then .plus else .minus else s.g.role i) = .plus ↔ _
  by_cases e : i=t ∨ i=d
  · have no : s.candidate i ≠ true := fun v => (_root_.not_or.mpr (a.off v)) e
    rw [ite_eq_left e]
    exact ⟨by intro eq; contradiction,fun m => False.elim (no (m.elim (fun p => p.1) h.candidate))⟩
  rw [ite_eq_right e]
  by_cases k : s.activeKey c (s.g.block i)
  · rw [ite_eq_left k]
    have one := fun m => a.keptPlus h (i:=i) m k
    split <;> grind
  rw [ite_eq_right k]
  exact ⟨Or.inr,fun m => m.resolve_left fun p => k p.2.1⟩

theorem retained (h : s.Catalogue sc) (m : s.g.role i = .plus) :
    (s.fold c t d).g.role i = .plus := (a.plus h i).mpr (.inr m)

theorem oldCandidate (h : s.Catalogue sc) (m : (s.fold c t d).g.role i = .plus) :
    s.candidate i = true := ((a.plus h i).mp m).elim (fun k => k.1) h.candidate

theorem below (m : s.candidate i = true) :
    (s.fold c t d).depth ((s.fold c t d).g.block i) ≤ s.depth (s.g.block i) := by
  rw [a.oldKey m,Cutout.fuse]
  change (if _ = s.tipKey c then s.born c else s.depth _) ≤ _
  split
  next inside =>
    rw [ite_eq_left (show c.leader s.g.block = s.tipKey c from rfl)]
    exact a.lower _ inside
  next out =>
    rw [ite_eq_right (show s.g.block i ≠ s.tipKey c from fun e => out (e ▸ a.tip))]
    exact Nat.le_refl _

#print axioms off
#print axioms oldHeight
#print axioms oldKey
#print axioms oldSide
#print axioms keptPlus
#print axioms plus
#print axioms retained
#print axioms oldCandidate
#print axioms below

end Plan
end ForestLine.Executable.Book
