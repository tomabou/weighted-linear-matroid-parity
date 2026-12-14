import PortChartSweepEdits

/-! A clear forward desk has no direct marked branch. Every actual wake and every actual same-root encounter strictly reduces the small combinatorial rank. Calm is demanded only after a verified clip, never after an arbitrary wake. -/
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

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Sweeper
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

namespace Clear
variable (h : OpenPhase sc u s w) (q : Clear s)
include q

omit [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
    [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem shift (δ : Lex P) : Clear (s.shift δ) := q

include h
omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem wake (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Clear (s.rising i j) := by
  intro l r ok
  have key : s.mark (s.desk.s.g.block l)=some ((s.rising i j).desk.s.entry l) := ok.2.2
  have away : s.desk.s.g.block l ≠ s.desk.s.g.block j := by
    intro eq
    have stem := (h.base.armed.ready.rest j m idle).2.2
    rw [←eq,key] at stem
    have bad := h.base.armed.quiet j m idle _ (.inl stem.2)
    have := (h.forward _ _ key).symm.trans bad
    contradiction
  have off := Desk.Discovery.off (x:=i) (p:=s.pool j) away
  have e : (s.rising i j).desk.s.entry l=s.desk.s.entry l := off.2.2.2.1
  rw [e] at key
  exact q _ _ ⟨off.1.symm.trans ok.1,off.2.2.1.symm.trans ok.2.1,key⟩

theorem structural (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    let c := s.desk.indexedFork i j
    s.desk.route s.mark c=.fuse ∧
      (2≤(c.keys s.desk.s.g.block).length ∨ s.mark (s.desk.s.tipKey c)=none) := by
  let v := h.base.armed.ready.live
  let c := s.desk.indexedFork i j
  have f : Fork v.family i j c := v.forkRead hit same
  change s.desk.route s.mark c=.fuse ∧ _
  unfold Desk.route
  split
  · rename_i one
    have p := v.direct hit f one
    cases e : s.mark (s.desk.s.g.block c.neck) with
    | none =>
      obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp one
      have l := f.leader
      have a := f.root.2.1
      rw [eq,List.mem_singleton] at l a
      have sameKey : s.desk.s.tipKey c=s.desk.s.g.block c.neck := l.trans a.symm
      exact ⟨rfl,.inr (sameKey.symm ▸ e)⟩
    | some d =>
      have ne : d≠c.neck := by
        rintro rfl
        have eq := (h.forward _ _ e).symm.trans f.root.1
        contradiction
      have m := h.base.armed.ready.active _ _ p.plus p.parent
      rw [e] at m
      have entry : s.desk.s.entry c.neck=d := m.2.resolve_right (fun bad=>ne bad.1)
      exact False.elim (q _ _ ⟨p.plus,p.parent,by rw [entry];exact e⟩ p.hit)
  · rename_i many
    have := f.positive
    exact ⟨rfl,.inl (by change 2≤(c.keys s.desk.s.g.block).length;omega)⟩

theorem joined (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    let z := s.joining i j
    rank z.desk z.mark<rank s.desk s.mark ∧ z.desk.s.Calm z.desk.shelf.M := by
  let v := h.base.armed.ready.live
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  let arrive (e : Response) : Frontline F P :=
    ⟨e.apply s.desk c t (t+1),e.next s.desk c (t+1) s.mark,s.pool⟩
  have f : Fork v.family i j c := v.forkRead hit same
  have fr := s.desk.fresh c
  have plan := v.book.plan rfl rfl f (v.free fr)
  obtain ⟨r,stem⟩ := h.base.plain.indexed v hit same
  obtain ⟨equ,legal⟩ := q.structural h hit same
  have rew : s.joining i j=arrive .fuse := congrArg arrive equ
  have after := v.clipped (u:=v.family) rfl rfl f hit fr
  dsimp only
  rw [rew]
  exact ⟨Potential.lost v f fr plan stem legal,after.1.exactMeet.mp after.2⟩

theorem step (e : s.next=some z) :
    rank z.desk z.mark<rank s.desk s.mark ∧
      (if s.desk.meet.isSome then z.desk.s.Calm z.desk.shelf.M else Clear z) := by
  unfold Frontline.next at e
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases g : s.desk.discover with
    | none => simp [g] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [g,Option.some.injEq] at e
      subst z
      have v := h.base.armed.ready.live
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered g
      have on := (ForestLine.Executable.Shelf.places v.sparse hit).2
      exact ⟨Potential.wake (x:=i) (s.pool j) on idle,q.wake h on idle i⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact q.joined h m same
    simp [same] at e

#print axioms joined
#print axioms step
end Clear
end Sweeper
end Exit
end PortChart
