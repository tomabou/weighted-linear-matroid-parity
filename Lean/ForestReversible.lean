import ForestFreshAt
import BoardShadow

/-!
# The runtime stage bit is available at every reversed sender

The condition is preserved by the actual initial sweep transitions
using only the current orientation directory. No unchosen wake branch
is assumed to have an unused stage bit.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
variable {F P : Type} {s : Log F P} {a : Desk F P}
  {i j d t r x y k : Nat} {c : Cutout}
  {mark : Nat → Option Nat} {pool : Nat → Roster}

def Reversible (s : Log F P) (mark : Nat → Option Nat) :=
  ∀ i, s.desk.s.g.role i = .plus → mark (s.desk.s.g.block i) = some i → s.finalStage i = false

namespace Reversible
theorem initial (a : Desk F P) (mark : Nat → Option Nat) :
    (BoardCalendar.init a).Reversible mark := fun _ _ _ => rfl

variable (h : s.Reversible mark)
include h

variable [Field F]

theorem cleared (y r : Nat) : (s.scrub y r).Reversible mark := h

theorem swung (m : mark (s.desk.s.g.block d) = some d) (r : Nat) :
    (s.swing d r).Reversible mark := by
  intro i mi eq
  change mark (s.desk.s.g.block i) = some i at eq
  change (s.desk.s.reorient d).g.role i = .plus at mi
  have out : s.desk.s.g.block i ≠ s.desk.s.g.block d := by
    intro u
    rw [u,m] at eq
    have e := Option.some.inj eq
    subst i
    simp [Book.reorient] at mi
  rw [Book.Turning.outside out] at mi
  simp [swing,enter,h i mi eq,out]

variable [IntModule P] [LE P] {sc : Scalars P}

omit [Field F] [LE P] in
theorem bumped (δ : Lex P) : (s.tick δ).Reversible mark := h

theorem awake (cover : s.Covered)
    (v : s.desk.LiveState sc) (r : s.desk.Sleeping sc mark pool)
    (q : s.desk.Quiet pool) (e : s.desk.Discovery x y) :
    (s.wake (pool y) x y).Reversible mark := by
  intro i mi label
  change mark (s.desk.s.g.block i) = some i at label
  change (s.desk.s.wake (pool y) x y).g.role i = .plus at mi
  by_cases eq : s.desk.s.g.block i = s.desk.s.g.block y
  · have axis := e.real v
    obtain ⟨u,_,d⟩ := r y axis e.idle
    rw [eq] at label
    rw [label] at d
    have site : (pool y).site i := .inl d.2
    have sent := (Desk.Discovery.inside (x:=x) (p:=pool y) eq).1.mp mi
    have ne : y ≠ (pool y).stem := by
      intro same
      rw [Roster.send,ite_eq_left same] at sent
      exact u.apart (d.2 ▸ sent)
    have bit := cover i (u.live i site).1 (q y axis e.idle i site)
    simp [wake,enter,bit,ne]
  have old := (Desk.Discovery.off (x:=x) (p:=pool y) eq).1.symm.trans mi
  simp [wake,enter,h i old label,eq]

theorem folded (v : s.desk.LiveState sc) (z : s.desk.s.Plan c t d) :
    (s.fold c t d).Reversible (Desk.Response.fuse.next s.desk c d mark) := by
  intro i mi label
  change (s.desk.s.fold c t d).g.role i = .plus at mi
  change Desk.Response.fuse.next s.desk c d mark ((s.desk.s.fold c t d).g.block i) =
    some i at label
  have cand := z.oldCandidate v.book mi
  have free := z.off cand
  rw [z.oldKey cand] at label
  have ext : ¬ s.desk.s.activeKey c (s.desk.s.g.block i) := by
    intro on
    rw [(z.keyTest i).mpr on,Desk.Response.next,ite_eq_left rfl] at label
    cases h : s.desk.s.before c with
    | none => simp [h] at label
    | some r =>
      rw [h,Option.map_some] at label
      exact free.2 (Option.some.inj label).symm
  have old := ((z.plus v.book i).mp mi).resolve_left (fun m => ext m.2.1)
  have neq := z.away ext
  rw [show c.fuse s.desk.s.g.block i = s.desk.s.g.block i from ite_eq_right ext,
    Desk.Response.next,ite_eq_right neq,ite_eq_right ext] at label
  simp [fold,enter,h i old label,ext,free.1,free.2]

#print axioms initial
#print axioms cleared
#print axioms swung
#print axioms bumped
#print axioms awake
#print axioms folded
end Reversible
end BoardCalendar.Log
