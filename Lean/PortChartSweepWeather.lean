import PortChartSweepCabinet

/-! The latest zero-price block has a witness still present after the full sweep. Its parent may have been edited by an earlier visit, so we reconstruct the equal-time exclusion from the completed zero pattern instead of assuming every partial sweep preserves it. -/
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

def Witness (s : Frontline F P) : Prop :=
  ∃ i j,FenceAt s.desk i j ∧
    (s.desk.s.g.block i=s.desk.s.g.block j → ∃ d,s.mark (s.desk.s.g.block i)=some d)

structure Weather (s : Frontline F P) (w : Books P) : Prop where
  season : Season s w
  anchor : w.paidAll ∨ Witness s

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Weather.paid (h : w.paidAll) : Weather s w := ⟨Season.fromPaid h,.inl h⟩

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Weather.wake (q : Weather s w) (v : s.desk.LiveState sc)
    (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Weather (s.rising i j) w := by
  refine ⟨q.season.wake v m idle i,q.anchor.imp_right ?_⟩
  rintro ⟨x,y,hit,mark⟩
  exact ⟨x,y,hit.wake v m idle i _,mark⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Pass.clear (trail : Pass sc u w s (order s) z) : Clear z := by
  intro i r ok
  have m : i∈z.desk.shelf.axes := trail.after.1.armed.ready.live.live ok.1
  rw [trail.structural.2.2.2.1] at m
  exact trail.all (scheduling s).1 _ ((scheduling s).2.mem_iff.mpr m) _ ok

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Pass.barrier (trail : Pass sc u w s (order s) z)
    (f : Forward z.desk z.mark) (bar : Witness s) : Witness z := by
  obtain ⟨i,j,r,marked⟩ := bar
  obtain ⟨eq,keys,_⟩ := trail.structural
  have left : z.desk.s.g.role i=.plus := by rw [eq];exact r.left
  have right : z.desk.s.g.role j=.plus := by rw [eq];exact r.right
  have tie : z.desk.s.g.h i+z.desk.s.g.h j=0 := by rw [eq];exact r.equal
  have top : z.desk.s.g.block i=z.desk.s.g.block j →
      ∃ d,z.mark (z.desk.s.g.block i)=some d := by rw [eq,keys];exact marked
  refine ⟨i,j,⟨left,right,tie,?_,fun no=>trail.after.2 _ _ left right no tie⟩,top⟩
  intro same parent prev k plus shared
  obtain ⟨d,key⟩ := top same
  have origin : z.desk.s.prev (z.desk.s.g.block k)=some parent := by rw [shared,prev]
  have stamp : z.mark (z.desk.s.g.block k)=some d := by rw [shared,key]
  have facing := trail.after.1.armed.ready.active k parent plus origin
  rw [stamp] at facing
  have bad : d≠k := by
    rintro rfl
    have := (f _ _ stamp).symm.trans plus
    contradiction
  have entry : z.desk.s.entry k=d := facing.2.resolve_right (fun o=>bad o.1)
  exact trail.clear _ _ ⟨plus,origin,by rw [entry];exact stamp⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Pass.weather (trail : Pass sc u w s (order s) z)
    (f : Forward z.desk z.mark) (old : Weather s w) : Weather z w := by
  rcases old.anchor with paid|witness
  · exact .paid paid
  obtain ⟨eq,keys,_⟩ := trail.structural
  obtain ⟨i,j,q,r⟩ := trail.barrier f witness
  refine ⟨?_,.inr ⟨i,j,q,r⟩⟩
  intro k m
  rcases old.season _ m with p|⟨_,key⟩
  · exact .inl p
  refine .inr ⟨⟨i,j,q⟩,?_⟩
  rw [eq,keys]
  exact key

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

omit [DecidableLE P] in
theorem Witness.fuse (v : a.LiveState sc) (hit : a.meet=some (i,j))
    (f : Fork v.family i j c) (fr : a.shelf.Fresh (a.tag c t b))
    (stem : a.s.before c=some r) (pool : Nat→ForestLine.Executable.Roster) :
    Witness ⟨a.clip c t b,Response.fuse.next a c b mark,pool⟩ := by
  refine ⟨i,j,FenceAt.folded v hit f fr,?_⟩
  obtain ⟨str,_,_⟩ := v.found hit
  have plan := v.book.plan (b:=v.family) rfl rfl f (v.free fr)
  have ci := v.book.candidate str.2.1
  have cj := v.book.candidate str.2.2
  intro same
  change (a.s.fold c t b).g.block i=(a.s.fold c t b).g.block j at same
  have kx : (a.s.fold c t b).g.block i=a.s.tipKey c := by
    rw [plan.oldKey ci,plan.oldKey cj] at same
    rw [plan.oldKey ci]
    by_cases hi : a.s.g.block i∈c.keys a.s.g.block
    · exact Book.fused hi
    by_cases hj : a.s.g.block j∈c.keys a.s.g.block
    · exact same.trans (Book.fused hj)
    exact False.elim (str.1 (by simpa only [Cutout.fuse,ite_eq_right hi,ite_eq_right hj] using same))
  refine ⟨b,?_⟩
  change Response.fuse.next a c b mark ((a.s.fold c t b).g.block i)=some b
  rw [kx]
  exact Band.put (a:=a) (c:=c) stem mark b

theorem Weather.join (old : Weather s w) (h : OpenPhase sc u s w) (q : Clear s)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    Weather (s.joining i j) (w.next s) := by
  have e : s.next=some (s.joining i j) := by simp [Frontline.next,hit,same]
  refine ⟨old.season.next h.base e,.inr ?_⟩
  have v := h.base.armed.ready.live
  have f := v.forkRead hit same
  obtain ⟨r,stem⟩ := h.base.plain.indexed v hit same
  have fuse := (q.structural h hit same).1
  unfold Frontline.joining Desk.resolve
  dsimp only
  rw [fuse]
  exact Witness.fuse v hit f (s.desk.fresh _) stem _

theorem Weather.next (old : Weather s w) (h : OpenPhase sc u s w) (q : Clear s)
    (step : s.next=some z) : Weather z (w.next s) := by
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases g : s.desk.discover with
    | none => simp [g] at step
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [g,Option.some.injEq] at step
      subst z
      have v := h.base.armed.ready.live
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered g
      have on := (ForestLine.Executable.Shelf.places v.sparse hit).2
      unfold Books.next;rw [m]
      exact old.wake v on idle i
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at step
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at step
      subst z
      exact old.join h q m same
    simp [same] at step

#print axioms Pass.weather
#print axioms Witness.fuse
#print axioms Weather.next
end Sweeper
end Exit
end PortChart
