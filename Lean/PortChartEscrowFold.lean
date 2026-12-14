import PortChartEscrowChild

/-! Transport the inherited real and dummy costs, odd support, signed DF2 and exposed prices through the whole non-direct clip. An actual source clip contributes no auxiliary pair or paid cut. -/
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
variable {w : Books P} {p : Nat → Lex P}

omit [DecidableEq F] [DecidableLE P] in
theorem forgetMarks {S : Nat → Nat → Bool} {q : Nat → Lex P} {cs buds : List Nat}
    (ll : a.Ledger S q cs p buds) : a.Ledger S q cs p [] :=
  ⟨ll.nonneg,fun _ m=>by contradiction,ll.prices,ll.dual⟩

def posted (w : Books P) (a : Desk F P) (c : Cutout) (t b : Nat) :=
  install w.p a.s.g.h (a.tag c t b)

namespace Escrow
variable (h : Escrow sc u a mark w) (fresh : a.shelf.Fresh (a.tag c t b))

include h fresh in
omit [DecidableEq F] in
theorem retain (m : k∈w.cs) :
    posted w a c t b (w.link k).1+posted w a c t b (w.link k).2=w.q k := by
  obtain ⟨x,y⟩ := h.axes m
  rw [posted,oldPrice fresh x,oldPrice fresh y]; exact h.due k m

include h fresh in
omit [DecidableEq F] in
theorem dueChild (free : k∉w.cs) (r : Nat) :
    let out := w.attach k (area a c t) (joint a t b r) (posted w a c t b)
    ∀ i∈out.cs,out.p (out.link i).1+out.p (out.link i).2=out.q i := by
  intro out i m
  rcases List.mem_cons.mp m with e|v
  · subst i
    rw [show out.link k=joint a t b r from ite_eq_left rfl,show out.q k=0 from ite_eq_left rfl]
    have l : out.p t = -a.s.g.h (a.tag c t b).gate := ite_eq_left rfl
    have rgt : out.p b = a.s.g.h (a.tag c t b).gate := by
      change install _ _ (a.tag c t b) _=_
      rw [install,ite_eq_right (show b≠(a.tag c t b).tip from fresh.2.2.symm),ite_eq_left (show b=(a.tag c t b).bud from rfl)]
    unfold joint
    split <;> dsimp only <;> rw [l,rgt] <;> grind
  have z : out.link i=w.link i ∧ out.sets i=w.sets i ∧ out.q i=w.q i :=
    Books.atOld free v
  rw [z.1,z.2.2]
  exact h.retain fresh v

include h fresh in
omit [DecidableEq F] in
theorem keptIdle (m : i∈(a.clip c t b).shelf.axes) (idle : (a.clip c t b).s.g.role i=.idle) :
    (a.clip c t b).s.g.h i=height w.sets w.cs (posted w a c t b) w.q i := by
  obtain ⟨old,was,_,_⟩ := Desk.LiveState.idleOrigin fresh m idle
  change (a.s.fold c t b).g.h i=_
  rw [(Book.oldAxis fresh old).1,h.passive i old was,ParityProgressWitness.height,
    ParityProgressWitness.height,posted,oldPrice fresh old]

variable [Std.IsLinearOrder P] [OrderedAdd P] {v : ParityUnits.Units a.s.g Nat}

include h fresh in
theorem folder (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (state : a.LiveState sc) (prev : v.prev=a.s.prev) (dep : v.depth=a.s.depth)
    (fork : Fork v i j c) :
    Escrow sc u (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  obtain ⟨_,dual,pay⟩ := folded g h.layout (h.paid g) state h.ledger h.loc prev dep fork fresh
  unfold Books.folder
  dsimp only
  cases stem : a.s.before c with
  | none =>
    exact ⟨h.toNetwork.source g fresh stem _,pay.pairs,fun _ m=>h.retain fresh m,
      forgetMarks dual,fun _ m e=>h.keptIdle fresh m e⟩
  | some r =>
    have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
    refine ⟨h.toNetwork.child g fresh stem free _,pay.pairs,h.dueChild fresh free r,
      forgetMarks (widenLedger dual free (area a c t)),?_⟩
    intro x m idle
    exact (h.keptIdle fresh m idle).trans
      (newMetrics (q:=w.q) (p:=posted w a c t b) (S:=w.sets) free (area a c t) x x).2.symm

#print axioms folder
end Escrow
end Exit
end PortChart
