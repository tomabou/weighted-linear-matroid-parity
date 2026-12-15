import WordPriceStatic
import BoardFast
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d l B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

theorem capped [Std.IsLinearOrder P] [OrderedAdd P] (h : Station sc u s w)
    (small : Interior π S s.desk s.mark w) (sender : Senders π S s.desk)
    (cap : w.cap s.desk s.mark = some (δ+δ)) :
    π.Small (3*S) (s.desk.s.origin-δ) := by
  obtain ⟨k,win,eq⟩ := Option.map_eq_some_iff.mp cap
  obtain ⟨mk,fall,_⟩ := Books.won win
  obtain ⟨d,owner,edge,pos⟩ := Books.fallRead fall
  have v := h.escrow.toNetwork
  obtain ⟨md,bd,no⟩ := v.marks _ _ owner
  have off := (sender d pos).small
  rw [h.escrow.ledger.prices _ (h.armed.ready.live.book.candidate pos), uncovered no] at off
  have ax := v.axes mk
  have t := h.escrow.due _ mk
  have ne := (v.own k mk k mk).mpr rfl
  have other : π.Small S (w.q k-w.p d) := by
    rw [←t]
    rcases edge with a|a
    · rw [a,show w.p (w.link k).1+w.p (w.link k).2-w.p (w.link k).1=w.p (w.link k).2 by grind]
      exact small _ ax.2 d (by rw [←v.inner k mk,owner]) (fun e => ne (by rw [←a,←e]))
    rw [a,show w.p (w.link k).1+w.p (w.link k).2-w.p (w.link k).2=w.p (w.link k).1 by grind]
    exact small _ ax.1 d owner (fun e => ne (by rw [←a,←e]))
  change w.q k+w.q k=δ+δ at eq
  have info := (off.add other).neg
  have eql : π.Whole (3*S) ((s.desk.s.origin-δ)+(s.desk.s.origin-δ)) := by
    rw [show s.desk.s.origin-δ+(s.desk.s.origin-δ)=
      -(w.p d-s.desk.s.origin+(w.q k-w.p d)) + -(w.p d-s.desk.s.origin+(w.q k-w.p d)) by grind only,
      show 3*S = S+S+S by omega]
    exact Axis.Whole.twice info
  exact eql.exact

theorem plus (sender : Senders π S a)
    (left : a.s.g.role i=.plus) (right : a.s.g.role j=.plus)
    (deadline : a.s.g.h i + a.s.g.h j=δ+δ) :
    π.Small (S+S) (a.s.origin-δ) := by
  have sum := ((sender i left).add (sender j right)).neg
  rw [show -(a.s.g.h i - a.s.origin + (a.s.g.h j - a.s.origin)) =
    a.s.origin-δ+(a.s.origin-δ) by grind only] at sum
  exact sum.exact

theorem meeting (send : Senders π S a) (rest : π.Small M (a.s.g.h j))
    (left : a.s.g.role i=.plus) (deadline : a.s.g.h i + a.s.g.h j+(a.s.g.h i+a.s.g.h j)=δ+δ) :
    π.Small (M+S+S) (a.s.origin-δ) := by
  have z := (rest.add (send i left).small).neg
  have doubles := Axis.Whole.twice z
  rw [show -(a.s.g.h j+(a.s.g.h i-a.s.origin)) + -(a.s.g.h j+(a.s.g.h i-a.s.origin)) =
    a.s.origin-δ+(a.s.origin-δ) by grind only] at doubles
  exact doubles.exact.mono (by omega)

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

def slack (n S : Nat) := margin n S + 3*S

theorem timed (h : Station sc u s w)
    (small : Interior π S s.desk s.mark w) (sender : Senders π S s.desk)
    (stable : Stationary π M s.desk s.mark w)
    (tick : s.desk.timed (w.cap s.desk s.mark) sc = some δ) :
    π.Small (M + slack w.cs.length S) (s.desk.s.origin-δ) := by
  have v := h.armed.ready.live
  rcases ((Desk.exactly v.sparse).mp tick).1 with cap|⟨i,j,hit,deadline,active⟩
  · exact (capped h small sender cap).mono (by unfold slack;omega)
  unfold ParityGuard.deadline at deadline
  dsimp only at deadline
  rcases hit.2.2 with both|⟨p,q⟩|⟨q,p⟩
  · rw [ite_eq_left both] at deadline
    exact (plus sender both.1 both.2 deadline).mono (by unfold slack;omega)
  · simp only [q,reduceCtorEq,and_false,↓reduceIte] at deadline
    have m : j∈s.desk.shelf.axes := List.mem_append_right _ (v.sparse.2 _ _ active).2
    exact (meeting sender (idle h small stable m q) p deadline).mono (by unfold slack;omega)
  · simp only [q,reduceCtorEq,false_and,↓reduceIte] at deadline
    have m : i∈s.desk.shelf.axes := List.mem_append_left _ (v.sparse.2 _ _ active).1
    rw [Lean.Grind.AddCommMonoid.add_comm (s.desk.s.g.h i)] at deadline
    exact (meeting sender (idle h small stable m q) p deadline).mono (by unfold slack;omega)

theorem event (h : Station sc u s w)
    (small : Interior π S s.desk s.mark w) (sender : Senders π S s.desk)
    (stable : Stationary π M s.desk s.mark w)
    (tick : s.desk.timed (w.cap s.desk s.mark) sc = some δ)
    (origin : π.Small B s.desk.s.origin) :
    π.Small (M+slack w.cs.length S) (s.desk.bump δ).s.origin ∧
    π.Small (B+(M+slack w.cs.length S)) δ ∧
    π.Whole (B+(M+slack w.cs.length S)) (δ+δ) := by
  have new := timed h small sender stable tick
  have step := origin.sub new
  rw [show s.desk.s.origin-(s.desk.s.origin-δ)=δ by grind only] at step
  exact ⟨new,step,Axis.Whole.twice step⟩

#print axioms capped
#print axioms event
end WordSize


