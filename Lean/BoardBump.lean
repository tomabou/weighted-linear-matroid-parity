import ForestDesk
/-!
Moving the directory at a positive deadline.  There is no padding or
phase hypothesis in this file.  A forward block and its input translate
by -δ.  Dormant ports of a reversed block translate by +δ, so their
price relative to the negative of the active stem is also unchanged.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityPriceRead
variable {F P : Type} [IntModule P]

def Book.bump (s : Book P) (δ : Lex P) : Book P :=
  {s with g := advance s.g δ, origin := s.origin - δ}

def Desk.bump (a : Desk F P) (δ : Lex P) : Desk F P := {a with s := a.s.bump δ}

namespace Book
variable {s : Book P} {i j k x r : Nat} {δ : Lex P}

theorem bumpSend (h : s.g.role i = .plus) :
    (s.bump δ).g.h i = s.g.h i - δ := by simp only [bump,advance,h,move]

def NotIdle (s : Book P) := ∀ i, s.candidate i = true → s.g.role i ≠ .idle

omit [IntModule P] in
theorem NotIdle.dormant (h : s.NotIdle) (m : s.candidate i = true)
    (n : s.g.role i ≠ .plus) : s.g.role i = .minus := by
  have p := h i m
  cases e : s.g.role i <;> grind only

variable [LE P] {sc : Scalars P}
namespace Catalogue
variable (v : s.Catalogue sc)
include v

theorem inputBump (sx : s.g.role x = .plus) (δ : Lex P) :
    (s.bump δ).input ((s.bump δ).prev (s.g.block x)) =
      s.input (s.prev (s.g.block x)) - δ := by
  change (s.bump δ).input (s.prev _) = _
  cases q : s.prev (s.g.block x) with
  | none => rfl
  | some y => exact bumpSend (v.parent x y sx q).1

theorem bumpCard (n : s.NotIdle) (sx : s.g.role x = .plus) (δ : Lex P) :
    (s.bump δ).Card sc (s.g.block x) := by
  rcases v.card _ sx with ⟨a,q⟩ | ⟨z,a,q⟩
  · refine .inl ⟨a,q.names,q.ports,?_,q.normal⟩
    intro i m
    rw [bumpSend ((q.names i).mp m).1,v.inputBump sx]
    have eq : s.g.h i - δ - (s.input (s.prev (s.g.block x)) - δ) =
        s.g.h i - s.input (s.prev (s.g.block x)) := by grind only
    rw [eq]
    exact q.price i m
  refine .inr ⟨z,a,q.parent,q.names,q.ports,q.stem,q.entry,?_,q.normal⟩
  have sz := ((q.names z).mpr rfl).1
  intro i m
  have e := (q.ports _).mpr (.inl m)
  have down := n.dormant e.1 (fun si => q.stem ((q.names _).mp ⟨si,e.2⟩ ▸ m))
  have up : (s.bump δ).g.h i = s.g.h i + δ := by simp only [bump,advance,down,move]
  rw [up,bumpSend sz]
  have eq : s.g.h i + δ - -(s.g.h z - δ) = s.g.h i - -s.g.h z := by grind only
  rw [eq]
  exact q.price i m

theorem bump (n : s.NotIdle) (δ : Lex P) : (s.bump δ).Catalogue sc := by
  refine ⟨fun _ sx => v.bumpCard n sx δ,?_⟩
  intro x r sx pr
  obtain ⟨sr,lt,notSend,tie⟩ := v.parent _ _ sx pr
  have down := n.dormant (v.entrance sx pr).1 notSend
  refine ⟨sr,lt,notSend,?_⟩
  change (s.bump δ).g.h r + (s.bump δ).g.h (s.gate (s.g.block x)) = 0
  rw [bumpSend sr]
  simp only [Book.bump,advance,down,move]
  grind only

end Catalogue
end Book

namespace Desk
variable {a : Desk F P}

omit [IntModule P] in
theorem awake (bound : a.unrestricted) (active : a.marked) (idle : a.neutral) :
    a.s.NotIdle := by
  intro i m h
  obtain ⟨x,sx,same⟩ := active i m
  exact idle _ (bound i m) h x sx same

variable [Field F] [LE P] [Std.IsLinearOrder P] [OrderedAdd P]
  {δ : Lex P} {cap : Lex P → Prop}

theorem bumpDual (dual : Feasible a.s.g a.shelf.M) (closed : Closed a.s.g a.shelf.M)
    (pos : 0 < δ) (e : First a.s.g cap a.shelf.M (δ+δ)) :
    Feasible (a.bump δ).s.g (a.bump δ).shelf.M :=
  update_feasible dual closed pos e

end Desk
#print axioms Book.Catalogue.bump
#print axioms Desk.bumpDual
end ForestLine.Executable
