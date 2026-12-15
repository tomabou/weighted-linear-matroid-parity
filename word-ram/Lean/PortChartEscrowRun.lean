import PortChartEscrowResolve
import ForestFreshAt

/-! A deterministic certificate accumulator following the actual equal-price runner. All stop, idle, direct, normal and source branches are covered. The same update theorem permits caller-supplied fresh names. -/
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

open ForestLine.Executable (Frontline Roster)
variable {w : Books P} {s z : Frontline F P} {pool : Nat → Roster}

namespace Escrow
omit [DecidableEq F] in
theorem woke (h : Escrow sc u a mark w) (idle : a.s.g.role j=.idle)
    (m : j∈a.shelf.axes) (sleeping : a.Sleeping sc mark pool) (quiet : a.Quiet pool) (i : Nat) :
    Escrow sc u (a.wake (pool j) i j) mark w := by
  refine ⟨⟨h.layout,⟨h.loc.scope,h.loc.block⟩,h.unique,h.whole,h.inner,h.real,h.own,h.marks⟩,
    h.ff,h.due,⟨h.ledger.nonneg,h.ledger.bare,?_,h.ledger.dual⟩,?_⟩
  · intro x on
    change (a.s.wake (pool j) i j).candidate x=true at on
    by_cases eq : a.s.g.block x=a.s.g.block j
    · have q : (pool j).site x := (Desk.Discovery.inside (a:=a) (p:=pool j) (x:=i) eq).2.1.mp on
      exact h.passive x (((sleeping j m idle).1.live x q).1) (quiet _ m idle x q)
    rw [(Desk.Discovery.off (p:=pool j) (x:=i) eq).2.1] at on
    exact h.ledger.prices x on
  intro x live now
  have out : a.s.g.block x≠a.s.g.block j :=
    fun e=>(Desk.Discovery.inside (p:=pool j) (x:=i) e).2.2 now
  exact h.passive x live ((Desk.Discovery.off (p:=pool j) (x:=i) out).1.symm.trans now)
end Escrow

def Books.fuse (w : Books P) (s : Frontline F P) (i j t b : Nat) :=
  let c := s.desk.indexedFork i j
  w.respond s.desk c t b (s.desk.route s.mark c)

variable [DecidableEq P]
def Books.next (w : Books P) (s : Frontline F P) :=
  match s.desk.meet with
  | none => w
  | some (i,j) => w.fuse s i j s.desk.vacant (s.desk.vacant+1)

def Books.loop : Nat → Frontline F P → Books P → Books P
  | 0,_,w => w
  | n+1,s,w => match s.next with
    | none => w
    | some z => loop n z (w.next s)

def Books.run (w : Books P) (s : Frontline F P) := loop (2*s.width+2) s w

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

namespace Escrow
variable (h : Escrow sc u s.desk s.mark w)
    (ar : s.Armed sc (normalized u) u.rows (ends (graph u)))
include h ar

theorem fuseAt (meet : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fresh : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let v := s.fuseAt i j t b
    Escrow sc u v.desk v.mark (w.fuse s i j t b) := by
  have f := ar.ready.live.forkRead meet same
  exact h.applied ar.ready.live ar.ready.table ar.ready.active f fresh rfl
    (ar.ready.live.routed ar.ready.active meet f)

theorem step (e : s.next=some z) : Escrow sc u z.desk z.mark (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      obtain ⟨_,_,idle,_,hit⟩ := ar.ready.live.discovered q
      exact h.woke idle (ForestLine.Executable.Shelf.places ar.ready.live.sparse hit).2
        ar.ready.rest ar.quiet i
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact h.fuseAt ar m same (s.desk.fresh _)
    simp [same] at e

theorem loop (n : Nat) :
    let z := (Frontline.loop n s).last
    Escrow sc u z.desk z.mark (Books.loop n s w) := by
  induction n generalizing s w with
  | zero => exact h
  | succ n ih =>
    rw [Frontline.loop,Books.loop]
    cases e : s.next with
    | none => exact h
    | some z => exact ih (h.step ar e) (ar.next e)

theorem run : Escrow sc u s.run.last.desk s.run.last.mark (w.run s) := h.loop ar _

theorem finish :
    let a := s.run.last.desk
    let q := w.run s
    Feasible sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E a.shelf.M a.shelf.K
      q.sets q.q q.cs q.p :=
  (h.run ar).valid ar.last.ready.table

#print axioms woke
#print axioms fuseAt
#print axioms run
#print axioms finish
end Escrow
end Exit
end PortChart
