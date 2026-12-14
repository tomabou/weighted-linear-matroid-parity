import BoardPageComplete
import BoardPageArchive
import PortChartContactOrdinary
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityGuard ParitySenderTrack
open SinglePortStart PortController
open Reopen.Gauge.Stack (extend)
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}
namespace Archive


structure Frame (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  ready : s.desk.Unsealed sc
  net : Network u s.desk s.mark w
  ports : Ports s.desk s.mark w
  active : s.desk.Facing sc s.mark
  table : s.desk.shelf.Grounded (normalized u) u.rows (ends (graph u))
  two : ∀ i r, s.desk.s.g.role i=.plus → s.desk.s.prev (s.desk.s.g.block i)=some r →
    s.mark (s.desk.s.g.block i)=none →
    ∀ j∈s.desk.shelf.axes,s.desk.s.g.block j=s.desk.s.g.block i ↔
      j=s.desk.s.entry i ∨ j=i

theorem Frame.live (a : Station sc u s w) : Frame sc u s w :=
  ⟨a.armed.ready.live.unsealed,a.escrow.toNetwork,a.ports,a.armed.ready.active,
    a.armed.ready.table,fun _ _=>a.two⟩

theorem Frame.hot (a : Turnstile sc u s w) : Frame sc u s w :=
  ⟨a.corner,a.escrow.toNetwork,a.ports,a.active,
    a.table,fun _ _=>a.two⟩

variable (a : Frame sc u s w) (f : Fork a.ready.family x y c) (st : s.desk.s.before c=some r)
include a f st
theorem markedMouth (distinct : c.i≠c.j) :
    s.mark (s.desk.s.g.block c.neck)=some (s.desk.s.mouth c) := by
  have neck : c.neck=c.i := by simp [Cutout.neck,distinct]
  have si := f.root.1
  have sj := ParitySenderTrack.start f.right
  have eq : s.desk.s.g.block c.j=s.desk.s.g.block c.neck := f.share.symm.trans
    (congrArg s.desk.s.g.block neck.symm)
  have neq : c.j≠c.neck := fun e=>distinct (neck.symm.trans e.symm)
  have pr : s.desk.s.prev (s.desk.s.g.block c.neck)=some r := f.root.2.2.trans st
  cases mb : s.mark (s.desk.s.g.block c.neck) with
  | none =>
    have gt := ((a.two _ _ si pr mb _ (a.ready.live sj)).mp eq).resolve_right neq
    rw [gt] at sj
    exact False.elim ((a.ready.book.parent _ _ si pr).2.2.1 sj)
  | some b =>
    have other : b≠c.neck := by
      intro e
      subst b
      have z := a.ports.sweep _ _ mb c.j (a.ready.live sj) eq neq
        (.inl (a.ready.book.candidate sj))
      rw [si,sj] at z
      contradiction
    have seen := a.active _ _ si pr
    rw [mb] at seen
    exact congrArg some (seen.2.resolve_right (fun e=>other e.1)).symm

theorem demoted (ci : s.desk.s.candidate i=true) (on : s.desk.s.activeKey c (s.desk.s.g.block i))
    (no : s.mark (s.desk.s.g.block i)≠some i) :
    s.desk.s.keep c i ∨ (c.i=c.j ∧ i=s.desk.s.mouth c) := by
  by_cases eq : i=s.desk.s.mouth c
  · right
    have enter := a.ready.book.entrance f.root.1 (f.root.2.2.trans st)
    refine ⟨Classical.byContradiction fun ne=>no ?_,eq⟩
    subst i
    rw [show s.desk.s.g.block (s.desk.s.mouth c)=s.desk.s.g.block c.neck from enter.2]
    exact markedMouth a f st ne
  exact .inl ⟨ci,on,.inr eq⟩

end Archive

#print axioms Archive.demoted
end PortChart.Exit
