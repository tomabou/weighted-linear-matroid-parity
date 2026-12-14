import ForestReversible
/-!
At dispatch use the mark read by the actual algorithm. A reversed
sender has not yet entered its final sender interval. No extra
geometric sign oracle is used to discharge the calendar premise.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
variable {R F P : Type} {s : Log F P} {a : Desk F P} {f : Frontline F P}
  {i j d t r x y k : Nat} {c : Cutout}
  {mark : Nat → Option Nat} {pool : Nat → Roster}

theorem routedMark (dir : a.route mark c = .swing d r) :
    mark (a.s.g.block d) = some d := by
  unfold Desk.route at dir
  split at dir
  · cases q : mark (a.s.g.block c.neck) with
    | none => rw [q] at dir; contradiction
    | some z =>
      rw [q] at dir
      by_cases e : z = c.neck
      · subst z
        simp only [↓reduceIte,Desk.Response.swing.injEq] at dir
        rw [←dir.1]; exact q
      simp [e] at dir
  contradiction

variable [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {sc : Scalars P} {A : R → Nat → F} {rows : List R} {xs : List Nat}
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Reversible.available (h : s.Reversible f.mark) (v : f.Armed sc A rows xs)
    (desk : s.desk = f.desk) (meet : f.desk.meet = some (i,j))
    (same : f.desk.ancestorAt i = f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j) = .swing d r) :
    s.finalStage d = false := by
  have live := v.ready.live
  have ok := live.routed v.ready.active meet (live.forkRead meet same)
  rw [dir] at ok
  apply h d <;> rw [desk]
  · cases ok with
    | swing p _ _ =>
      obtain ⟨_,u⟩ := p.reverse
      exact ((u.names d).mpr rfl).1
  exact routedMark dir

#print axioms routedMark
#print axioms Reversible.available
end BoardCalendar.Log
