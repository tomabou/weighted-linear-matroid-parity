import BoardCalibration
/-!
The post-drop reroute, label allocation and arm execution do not
consult hidden clock entries. Consequently their unmodified execution
can be recovered from a charged execution by a commuting square.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Log
variable {f : Nat → Lex P} {level width off : Nat}
omit [LE P] [Field F] [IntModule P] in
theorem tintWalk : cascade q pool (s.recolor f) r xs =
    (cascade q pool s r xs).recolor f := by
  induction xs generalizing s r with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨x,y⟩ := a
    exact ih (s:=s.wake (pool (q.key x)) r x) (r:=y)

omit [LE P] in
theorem tintSpread : (s.before b δ).spread b k m δ q p width =
    (s.spread b k m δ q p width).recolor (BoardHeight.h b) := by
  unfold spread
  rw [tickBack]
  rfl

omit [LE P] in
theorem tintOpen : (s.before b δ).openArm b k m δ q pool r p xs =
    (s.openArm b k m δ q pool r p xs).recolor (BoardHeight.h b) := by
  unfold openArm
  rw [tintSpread,tintWalk]

omit [LE P] [Field F] [IntModule P] in
theorem Packed.strip (h : (s.recolor f).Packed q pool r level xs) :
    s.Packed q pool r level xs := by
  induction xs generalizing r level with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨h,v⟩ := h
    exact ⟨⟨h.address,h.input,h.parent,h.rank,h.exit,h.states⟩,ih v⟩

theorem bareTraverse (loc : s.Within q off xs) (vac : s.Vacant q off xs)
    (nd : (keys q.key xs).Nodup) :
    History sc s (cascade q pool s r xs) := by
  induction xs generalizing s r with
  | nil => exact .same _
  | cons h tail ih =>
    obtain ⟨x,y⟩ := h
    have l := loc x y List.mem_cons_self
    have free := fun i hi => mt (fun eq => Eq.trans eq l) (vac _ List.mem_cons_self i hi)
    exact .thenDo (.reattach (pool (q.key x)) r x free)
      (ih (s:=s.wake (pool (q.key x)) r x) (r:=y)
        (fun i j m => loc i j (List.mem_cons_of_mem _ m)) (vac.next l nd)
        (List.nodup_cons.mp nd).2)
end Log

namespace Calibration
variable (u : Calibration s b k r g m sc δ) {width : Nat}
include u

theorem spreadHistory (good : ParentReady b k) :
    History sc (s.tick δ) (s.spread b k m δ q p width) := by
  obtain ⟨n,bn⟩ := u.backward
  exact .thenDo (.drop m (fun i => s.offset + q.key i) (fun i => s.offset + q.key (2*i))
    ⟨u.chart.axes,u.chart.matrix,u.chart.dummies,u.chart.extras⟩ u.valid good.coherent good.latch u.br.zero u.part n bn)
    (.layout (List.Perm.refl _) (List.Perm.refl _) (fun _ _ => rfl) (fun _ _ => rfl))

theorem history (good : ParentReady b k) (lay : Inside q G b k g)
    (h : Thread (s.before b δ) b k g r m sc δ q pool e p xs) :
    History sc (s.tick δ) (s.openArm b k m δ q pool r p xs) := by
  have loc := (u.priced.named (width:=xs.length) (p:=p) lay).ofRoute lay.layout h.route
  have vac := u.priced.vacant (xs:=xs) (q:=q) (width:=xs.length) (p:=p)
  rw [Log.tintSpread] at loc vac
  exact .thenDo (u.spreadHistory good) (Log.bareTraverse (off:=s.offset) loc vac h.unique)

#print axioms history
end Calibration
end BoardCalendar
