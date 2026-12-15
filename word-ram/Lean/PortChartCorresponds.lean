import PortChartExposureBorn
import PortChartSweepHook

/-! The finite Book labels are exactly the real pairs of the
rectangular representation. The live roster's renamed owner is
always the block of the even real endpoint. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open PortController (grand)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {a : Desk F P} {c : Cutout} {t b : Nat} {L : List Nat}

structure Corresponds (u : Input F P) (a : Desk F P) : Prop where
  labels : a.s.ls=List.range (grand u)
  sign : a.s.sign=ForestLine.coeff a.shelf.B
  owner : ∀l∈List.range (grand u),a.s.owner l=a.s.g.block (2*l)

namespace Corresponds

theorem launch (T : TensorBlocks.Table) (x : Ctrl F P) :
    Corresponds u (PortLaunch.frontline u sc T x).desk := by
  refine ⟨rfl,rfl,fun l _=>?_⟩
  change l=(2*l)/2
  omega

theorem restart (g : Tray F) (origin : Lex P) (routes : Nat→List Nat) :
    Corresponds u (stage u g w origin routes).desk :=
  ⟨rfl,rfl,fun _ _=>rfl⟩

theorem pass (old : Corresponds u s.desk) (trail : Sweeper.Pass sc u w s L z) :
    Corresponds u z.desk := by
  obtain ⟨book,_,_,_,basis,_⟩ := trail.structural
  exact ⟨book.symm ▸ old.labels, basis.symm ▸ (book.symm ▸ old.sign),book.symm ▸ old.owner⟩

theorem clock (old : Corresponds u s.desk) (δ : Lex P) :
    Corresponds u (s.shift δ).desk :=
  ⟨old.labels,old.sign,old.owner⟩

theorem awake (old : Corresponds u s.desk) (i j : Nat) :
    Corresponds u (s.rising i j).desk :=
  ⟨old.labels,old.sign,old.owner⟩

theorem fold (old : Corresponds u s.desk) (base : OpenPhase sc u s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Corresponds u (s.desk.clip c t b) := by
  let a := s.desk
  have scb : (a.clip c t b).shelf.B=a.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag c t b)).1
  refine ⟨old.labels,?_ ,?_⟩
  · rw [scb]
    exact old.sign
  intro l m
  have m' := List.mem_range.mp m
  have p := PortLaunch.fullPair (u:=u) base.even m'
  have inA : 2*l∈a.shelf.axes := Desk.realAxis
    (base.base.armed.ready.table.part.subset (bothEnds p).1)
  change (a.s.fold c t b).owner l=(a.s.fold c t b).g.block (2*l)
  rw [(Book.oldAxis fresh inA).2]
  change (if a.s.activeKey c (a.s.owner l) then a.s.tipKey c else a.s.owner l)=_
  rw [old.owner l m]
  rfl

theorem step (old : Corresponds u s.desk) (base : OpenPhase sc u s w)
    (clear : Sweeper.Clear s) (e : s.next=some z) :
    Corresponds u z.desk := by
  unfold Frontline.next at e
  cases hit : s.desk.meet with
  | none =>
    rw [hit] at e
    cases ed : s.desk.discover with
    | none => simp [ed] at e
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [ed,Option.some.injEq] at e
      subst z
      exact old.awake i j
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [hit] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (clear.structural base hit same).1
      change Corresponds u (how.apply s.desk c t (t+1))
      rw [resp]
      exact old.fold base (s.desk.fresh c)
    simp [same] at e
end Corresponds

def corresponds (u : Input F P) (s : Frontline F P) (_ : Books P) (_ : Unit) :=
  Corresponds u s.desk

theorem correspondsHook (sc : Scalars P) (u : Input F P) :
    Sweeper.Hook sc u (fun _ _ (h : Unit)=>h) (corresponds u) :=
  ⟨fun _ _ _ old _ _ _=>Corresponds.clock old _,
    fun base _ _ old clear e=>Corresponds.step old base clear e,
    fun _ _ _ old trail=>Corresponds.pass old trail⟩

#print axioms Corresponds.launch
#print axioms Corresponds.fold
#print axioms correspondsHook
end PortChart.Exit.Reopen.Gauge
