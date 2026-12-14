import BoardCalendar
/-!
Instantiate the bit ledger on the actual wake and clip operations.
Neither operation reinitializes the heights or assumes the support of
the matrix was static. A backward-to-forward change consumes the one
reversible sender period of that unit's bud.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  FiveScanOuter
variable {F P : Type} {s : Log F P} {b : Desk F P} {c : Cutout} {p : Roster}
  {i j x y k t d : Nat}

def paste (s : Log F P) (M K : Nat → Nat → F) :=
  s.enter {s.desk with shelf := {s.desk.shelf with M := M, K := K}} (fun _ => false)

theorem matrix (M K : Nat → Nat → F) : s.flat (s.paste M K) := by
  apply Legal.flatStep
  exact ⟨fun _ h n => False.elim (n h),fun _ _ _ si => .inl si,fun _ _ _ => rfl⟩

def wake (s : Log F P) (p : Roster) (x y : Nat) :=
  s.enter (s.desk.wake p x y) fun i =>
    decide (s.desk.s.g.block i = s.desk.s.g.block y ∧ y = p.stem)

def turn (s : Log F P) (p : Roster) (x : Nat) := s.wake p x p.stem

theorem assigned (m : s.desk.s.g.block i = s.desk.s.g.block p.stem) :
    (s.turn p x).finalStage i = true := by simp [turn,wake,enter,m]

theorem reverse (old : ∀ j, s.desk.s.At (s.desk.s.g.block p.stem) j → j = p.stem)
    (available : s.finalStage p.stem = false) : s.flat (s.turn p x) := by
  apply Legal.flatStep
  refine ⟨fun _ h n => False.elim (n h),?_,fun _ _ _ => rfl⟩
  intro i _ _ si
  by_cases eq : s.desk.s.g.block i = s.desk.s.g.block p.stem
  · have same := old _ ⟨si,eq⟩
    subst i
    exact .inr ⟨available,decide_eq_true ⟨rfl,rfl⟩⟩
  exact .inl ((Desk.Discovery.off (p:=p) (x:=x) eq).1.trans si)

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

theorem discovery (v : s.desk.LiveState sc) (e : s.desk.Discovery x y) :
    s.flat (s.wake p x y) := by
  apply Legal.flatStep
  exact ⟨fun _ h n => False.elim (n h),fun _ _ _ si => .inl (e.keep v p si),fun _ _ _ => rfl⟩

def fold (s : Log F P) (c : Cutout) (t d : Nat) :=
  s.enter (s.desk.clip c t d) (fun i =>
    decide (s.desk.s.activeKey c (s.desk.s.g.block i) ∨ i = t ∨ i = d))

theorem fused (v : s.desk.LiveState sc) (a : s.desk.s.Plan c t d)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d))
    (nt : s.used t = false) (nd : s.used d = false) : s.flat (s.fold c t d) := by
  apply Legal.flatStep
  constructor
  · intro i m no
    have q := (Shelf.axisRead (s:=s.desk.shelf) (d:=s.desk.tag c t d)).mp m
    rcases (q.resolve_left no).2 with l|r
    · change i = t at l; exact l.symm ▸ nt
    change i = d at r; exact r.symm ▸ nd
  · exact fun _ _ _ si => .inl (a.retained v.book si)
  intro i m _
  exact (Book.oldAxis fresh m).1

omit [Field F] in
theorem exposed (n : ForestChain.Node Nat s.desk.s.ls
    (s.desk.s.Own (s.desk.s.g.block p.stem)))
    (e : s.desk.s.Backward sc (s.desk.s.g.block p.stem) p.stem n)
    (available : s.finalStage p.stem = false) : s.flat (s.turn p x) :=
  reverse (fun i => (e.names i).mp) available

#print axioms matrix
#print axioms reverse
#print axioms discovery
#print axioms fused
#print axioms exposed
end BoardCalendar.Log
