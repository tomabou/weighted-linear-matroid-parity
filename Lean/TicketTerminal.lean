import TicketRoute
import TicketExchange

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Finish a defect-two immediate crossing using the executed basis
change. The same change at larger defect returns a valid smaller-defect
basis and continuation certificates. The partial solver only answers
when a search has finished. The total reference solver explicitly
falls back to subset enumeration on unresolved searches. -/
namespace TicketTerminal
open Lean.Grind ParityCode ParityPrice ParityBud ParityCollision
  ParityDefect ParityBridge ParityPad ParityLoop ParityInvariant
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
    [DecidableEq P] [DecidableLE P] (u : Input F P) (sc : Scalars P)

def finish (pair : List Nat × List Nat) : Option Answer :=
  if defect pair.1 (lines u) = 2 then some (result u sc pair.2) else none

/-- No enumeration. Outer none means an unresolved search. Inner none
is the certified nonexistence answer to the original problem. -/
def solve : Option Answer :=
  match ParityEncounter.run u sc with
  | .solved a => some a
  | .merge t z => (TicketRoute.attempt u sc t z).bind (finish u sc)
  | _ => none

def total : Answer :=
  match solve u sc with
  | some a => a
  | none => ParityEnumerate.fallback u.a u.rows u.G u.w

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Progress (B B' : List Nat) : Prop where
  base : Basis (matrix u) u.rows B
  updated : Basis (matrix u) u.rows B'
  decrease : defect B (lines u) = defect B' (lines u) + 2
  continuation : ∃ z : Collision u B B' (Lex P), Trace u sc (drop P) z ∧
    After z ∧ Carried z ∧ z.new.length ≤ 3 ∧
    Nonempty (ParityInvariantCarry.Follow u sc (drop P) z)
  terminal : defect B (lines u) = 2 → Approved u (result u sc B') ∧ u.right (result u sc B')

variable {u sc} {B B' : List Nat}

theorem certificate (w : Packet.Ticket u sc) {i j : Nat}
    (f : ParityExplore.meet w.p = some (i,j))
    (diff : ParitySenderTrack.root w.p.units i ≠ ParitySenderTrack.root w.p.units j) :
    Progress u sc w.p.B (TicketExchange.basis w i j) := by
  have base : Basis (matrix u) u.rows w.p.B := by rw [w.hit.basis]; exact w.h.1.basis
  have tr := TicketExchange.trace w f diff
  obtain ⟨after,carry,updated,decr,small,follow⟩ := TicketExchange.progress w f diff
  refine ⟨base,updated,decr,⟨_,tr,after,carry,small,follow⟩,?_⟩
  intro two
  obtain ⟨z,last⟩ := ParityInvariant.last tr base two
  exact ParityLoop.exit sc (drop P) z last base (by omega)

theorem attempt {t : ParityInit.Table Nat F} {z : ParityGrowthSolve.Result P}
    (merge : ParityEncounter.run u sc = .merge t z)
    (done : TicketRoute.attempt u sc t z = some (B,B')) : Progress u sc B B' := by
  obtain ⟨w,i,j,f,diff,rfl,rfl⟩ := TicketRoute.witness merge done
  exact certificate w f diff

theorem step (done : TicketRoute.step u sc = some (B,B')) : Progress u sc B B' := by
  rw [TicketRoute.step] at done
  split at done
  next merge => exact attempt merge done
  contradiction

theorem terminal (done : TicketRoute.step u sc = some (B,B'))
    (two : defect B (lines u) = 2) :
    solve u sc = some (result u sc B') ∧
      Approved u (result u sc B') ∧ u.right (result u sc B') := by
  refine ⟨?_,(step done).terminal two⟩
  rw [TicketRoute.step] at done
  split at done
  next merge => simp [solve,merge,done,finish,two]
  contradiction

theorem sound {a : Answer} (e : solve u sc = some a) :
    Approved u a ∧ u.right a := by
  rw [solve] at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    exact ParityEncounter.sound u sc h
  next merge =>
    obtain ⟨⟨x,y⟩,h,eq⟩ := Option.bind_eq_some_iff.mp e
    have pr := attempt merge h
    simp only [finish] at eq
    split at eq
    next two =>
      obtain rfl := Option.some.inj eq
      exact pr.terminal two
    contradiction
  contradiction

theorem correct (u : Input F P) (sc : Scalars P) : u.right (total u sc) := by
  rw [total]
  split
  next _ h => exact (sound h).2
  exact ParityEnumerate.fallback_correct u.a u.rows u.G u.w List.nodup_range

#print axioms certificate
#print axioms attempt
#print axioms step
#print axioms terminal
#print axioms sound
#print axioms correct
end TicketTerminal
