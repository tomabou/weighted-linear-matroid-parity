import BoardBump
import BoardDeadline
import ForestProtection
/-!
Positive-time desk updates.  The general transfer theorem permits a
new matrix that agrees on old nonpositive entries.  The executable
minimum scan is the no-cap branch, with the original matrix left intact.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressNext
variable {F P : Type} [IntModule P] [Field F] [LE P]
  {a : Desk F P} {δ : Lex P} {sc : Scalars P}

def pulse (a : Desk F P) (sc : Scalars P) [DecidableLE P] [DecidableEq F] :=
  (BoardFlux.Clock.delta a.s.g a.shelf.M sc a.shelf.rows a.shelf.cols).map
    (fun δ => (δ,a.bump δ))

variable [Std.IsLinearOrder P] [OrderedAdd P] {cap : Lex P → Prop}
namespace LiveState
variable (v : a.LiveState sc)
include v

theorem advanceTo {q : Shelf F} (unchanged : q.axes = a.shelf.axes)
    (sp : q.Sparse) (same : Same a.s.g a.shelf.M q.M)
    (closed : Closed a.s.g a.shelf.M) (p : 0 < δ)
    (e : First a.s.g cap q.M (δ+δ)) : (Desk.mk q (a.s.bump δ)).LiveState sc := by
  have old := same_feasible v.dual same
  exact {
    sparse := sp
    book := v.book.bump (fun _ => v.notIdle) δ
    links := v.links.moved v.book same (δ:=δ) rfl rfl rfl
    bound := fun i m => unchanged.symm ▸ v.bound i m
    protect := Book.Protected.motion v.book v.dual same p rfl rfl rfl
    dual := update_feasible old (closed_same closed same) p e
    active := v.active
    idle := fun i hi => v.idle i (unchanged ▸ hi)
  }

theorem bump (closed : Closed a.s.g a.shelf.M) (p : 0 < δ)
    (e : First a.s.g cap a.shelf.M (δ+δ)) : (a.bump δ).LiveState sc :=
  v.advanceTo rfl v.sparse (fun _ _ _ _ => rfl) closed p e

theorem pulse [DecidableLE P] [DecidableEq F] (closed : Closed a.s.g a.shelf.M)
    (p : 0 < δ) (e : First a.s.g (limit []) a.shelf.M (δ+δ)) :
    a.pulse sc = some (δ,a.bump δ) ∧ (a.bump δ).LiveState sc ∧
      ¬ Closed (a.bump δ).s.g (a.bump δ).shelf.M := by
  refine ⟨?_,v.bump closed p e,update_opens e.1 (by simp [limit])⟩
  rw [Desk.pulse,BoardFlux.Clock.scanned _ _ _ _ _ v.sparse.2 e]
  rfl

end LiveState
#print axioms LiveState.advanceTo
#print axioms LiveState.bump
#print axioms LiveState.pulse
end ForestLine.Executable.Desk
