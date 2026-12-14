import PortChartEscrowFold

/-! Routed equal-time collisions: no branch is selected by a proof. Both direct branches recover their actual bare donor from the maintained mark bank; the non-direct branch sets up a normal or source clip. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ForestLine.Executable.Desk (Response)
variable {w : Books P} {resp : Response}

def Books.respond (w : Books P) (a : Desk F P) (c : Cutout) (t b : Nat) :
    Response → Books P
  | .fuse => w.folder a c t b
  | .swing _ _ => w
  | .scrub _ _ => w

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem scrubMark (route : a.route mark c=.scrub i r) :
    ∃ d,mark (a.s.g.block i)=some d ∧ d≠i := by
  unfold Desk.route at route
  split at route
  · cases m : mark (a.s.g.block c.neck) with
    | none => simp [m] at route
    | some d =>
      rw [m] at route
      by_cases eq : d=c.neck
      · simp [eq] at route
      simp only [ite_eq_right eq,Response.scrub.injEq] at route
      rw [←route.1]
      exact ⟨d,m,eq⟩
  contradiction

omit [DecidableEq F] [DecidableLE P] in
theorem scrubEntry (facing : a.Facing sc mark)
    (route : a.route mark c=.scrub i r) (direct : a.Direct i r) :
    mark (a.s.g.block i)=some (a.s.entry i) := by
  obtain ⟨d,m,ne⟩ := scrubMark route
  have z := facing i r direct.plus direct.parent
  rw [m] at z
  have entry : a.s.entry i=d := z.2.resolve_right (fun h=>ne h.1)
  rw [entry];exact m

namespace Escrow
variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq F] in
theorem scrub (h : Escrow sc u a mark w) (state : a.LiveState sc)
    (marked : mark (a.s.g.block i)=some (a.s.entry i)) (direct : a.Direct i r) :
    Escrow sc u (a.scrub i r) mark w := by
  have dual := ((h.marked marked).cleared state direct List.mem_cons_self).1
  exact ⟨⟨h.layout,⟨h.loc.scope,h.loc.block⟩,h.unique,h.whole,h.inner,h.real,h.own,h.marks⟩,
    h.ff,h.due,forgetMarks dual,h.passive⟩

omit [DecidableEq F] in
theorem swing (h : Escrow sc u a mark w)
    (marked : mark (a.s.g.block d)=some d) (turn : a.s.Turning sc d r) :
    Escrow sc u (a.swing d r) mark w := by
  have dual := ((h.marked marked).turned turn List.mem_cons_self).1
  exact ⟨⟨h.layout,⟨h.loc.scope,h.loc.block⟩,h.unique,h.whole,h.inner,h.real,h.own,h.marks⟩,
    h.ff,h.due,forgetMarks dual,fun i m idle=>h.passive i m (Desk.LiveState.swingIdle idle).1⟩

variable [LT P] [Std.LawfulOrderLT P]

theorem applied (h : Escrow sc u a mark w) (state : a.LiveState sc)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (facing : a.Facing sc mark) (fork : Fork state.family i j c)
    (fresh : a.shelf.Fresh (a.tag c t b)) (route : a.route mark c=resp)
    (legal : a.Admissible sc c resp) :
    Escrow sc u (resp.apply a c t b) (resp.next a c b mark) (w.respond a c t b resp) := by
  cases legal with
  | fuse _ => exact h.folder fresh g state (v:=state.family) rfl rfl fork
  | scrub direct _ => exact h.scrub state (scrubEntry facing route direct) direct
  | swing turn _ _ => exact h.swing (Desk.swingRead route) turn

theorem resolved [DecidableEq P] (h : Escrow sc u a mark w) (state : a.LiveState sc)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (facing : a.Facing sc mark) (meet : a.meet=some (i,j)) (same : a.ancestorAt i=a.ancestorAt j) :
    let c := a.indexedFork i j
    let z := a.resolve mark i j
    Escrow sc u z.1 z.2 (w.respond a c a.vacant (a.vacant+1) (a.route mark c)) := by
  have f := state.forkRead meet same
  exact h.applied state g facing f (a.fresh _) rfl (state.routed facing meet f)

#print axioms applied
#print axioms resolved
end Escrow
end Exit
end PortChart
