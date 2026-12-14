import ForestDeskSides

/-!
# Turning a reversed occupied block at a direct parent collision

The outgoing bud d has just met its own parent. Its previous entrance
g has the same height. It can take over every child of d; all other
parent addresses are unchanged. No fresh cut or extra address is used.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
variable {P : Type} {s : Book P} {d i j k r z : Nat}

def entry (s : Book P) (d : Nat) := s.gate (s.g.block d)

def redirect (s : Book P) (d i : Nat) :=
  if i = d then s.entry d else i

def reorient (s : Book P) (d : Nat) : Book P :=
  { s with
    g := { s.g with
      role := fun i =>
        if s.g.block i = s.g.block d then
          if s.candidate i = true ∧ i ≠ d then .plus else .minus
        else s.g.role i }
    prev := fun k => (s.prev k).map (s.redirect d)
    gate := fun k => if k = s.g.block d then d else s.gate k }

variable [IntModule P] [LE P] {sc : Scalars P}

def ReverseAt (s : Book P) (sc : Scalars P) (d : Nat) :=
  ∃ n, s.Backward sc (s.g.block d) d n

structure Turning (s : Book P) (sc : Scalars P) (d r : Nat) : Prop where
  book : s.Catalogue sc
  reverse : s.ReverseAt sc d
  parent : s.prev (s.g.block d) = some r
  tight : s.g.h r + s.g.h d = 0

namespace Turning
variable (a : s.Turning sc d r)
include a

theorem sends : s.g.role d = .plus := by
  obtain ⟨n,w⟩ := a.reverse
  exact ((w.names d).mpr rfl).1

theorem marked : s.Exposed (s.g.block d) (s.entry d) :=
  a.book.entrance a.sends a.parent

theorem off : s.g.role (s.entry d) ≠ .plus :=
  (a.book.parent _ _ a.sends a.parent).2.2.1

theorem different : s.entry d ≠ d := fun e => a.off (e.symm ▸ a.sends)

theorem equal : s.g.h (s.entry d) = s.g.h d := by
  have eq := (a.book.parent _ _ a.sends a.parent).2.2.2
  have tie := a.tight
  unfold entry
  grind only

theorem outer : s.g.block r ≠ s.g.block d := by
  have lt := (a.book.parent _ _ a.sends a.parent).2.1
  intro e
  rw [e] at lt
  exact Nat.lt_irrefl _ lt

theorem earlier : (s.reorient d).prev (s.g.block d) = some r := by
  have diff : r ≠ d := fun e => a.outer (congrArg _ e)
  simp only [reorient,a.parent,Option.map_some,redirect,ite_eq_right diff]

theorem price (i : Nat) : s.g.h (s.redirect d i) = s.g.h i := by
  unfold redirect
  split
  · next e => exact a.equal.trans (congrArg _ e.symm)
  rfl

theorem group (i : Nat) : s.g.block (s.redirect d i) = s.g.block i := by
  unfold redirect
  split
  · next e => exact a.marked.2.trans (congrArg _ e.symm)
  rfl

theorem newPort : (s.reorient d).g.role (s.entry d) = .plus := by
  simp only [reorient,ite_eq_left a.marked.2,ite_eq_left (And.intro a.marked.1 a.different)]

theorem oldPort (mi : s.g.role i = .plus) (ne : i ≠ d) : s.g.block i ≠ s.g.block d := by
  obtain ⟨_,w⟩ := a.reverse
  exact fun e => ne ((w.names i).mp ⟨mi,e⟩)

theorem carries (mi : s.g.role i = .plus) :
    (s.reorient d).g.role (s.redirect d i) = .plus := by
  by_cases e : i = d
  · rw [e,redirect,ite_eq_left rfl]; exact a.newPort
  have ex := a.oldPort mi e
  simp only [redirect,ite_eq_right e,reorient,ite_eq_right ex,mi]

omit a [LE P] [IntModule P] in
theorem outside (out : s.g.block i ≠ s.g.block d) :
    (s.reorient d).g.role i = s.g.role i := by
  simp only [reorient,ite_eq_right out]

theorem base (k : Nat) :
    (s.reorient d).input ((s.reorient d).prev k) = s.input (s.prev k) := by
  change (s.reorient d).input ((s.prev k).map (s.redirect d)) = _
  cases s.prev k with
  | none => rfl
  | some i => exact a.price i

omit a [LE P] [IntModule P] in
theorem extAt (out : k ≠ s.g.block d) (i : Nat) :
    (s.reorient d).At k i ↔ s.At k i := by
  by_cases e : s.g.block i = k
  · have ext : s.g.block i ≠ s.g.block d := fun f => out (e.symm.trans f)
    rw [At,At,outside ext]
    rfl
  exact iff_of_false (fun v => e v.2) (fun v => e v.2)

#print axioms sends
#print axioms marked
#print axioms off
#print axioms different
#print axioms equal
#print axioms outer
#print axioms earlier
#print axioms price
#print axioms group
#print axioms newPort
#print axioms oldPort
#print axioms carries
#print axioms outside
#print axioms base
#print axioms extAt
end Turning
end ForestLine.Executable.Book
