import WordGaugeShift
import WordSalary
namespace WordOrbit.Raw.Birth
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T:TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t r : Nat} {δ : Lex P} {c : Cutout}
open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud BoardCalendar BoardWalk
open WordRelative.Source WordRelative


theorem foldAxis {s:Book P} (pos:(s.fold c t d).g.role i=.plus) :
    s.candidate i=true ∨ s.g.role i=.plus := by
  simp only [Book.fold] at pos
  split at pos
  · contradiction
  split at pos
  · split at pos
    · exact .inl (by rename_i p;exact p.1)
    contradiction
  exact .inr pos

theorem opening {l : Log F P} {q : Pocket F P}
    {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
    {base : RoundState sc u s w routes storage}
    (run : base.Release l δ t d k q) (evt : base.Trigger δ) (same : l.desk=s.desk)
    (fresh : q.result.spent=true→l.FreePair t d)
    (pos:q.result.front.desk.s.g.role i=.plus)
    (off:s.desk.s.g.role i≠.plus):
    i∈s.desk.shelf.axes ∧
    (∃d,s.mark (s.desk.s.g.block i)=some d ∧ s.desk.s.g.role d=.plus ∧
       H q.result.book i=H w i+δ):=by
  let st:=base.mounted.st
  let next:=w.tick s.desk s.mark δ
  let rest:=Station.forgetKey next k
  have before (j:Nat) (m:j∈ends (graph u)++ends rest.ds):j∈s.desk.shelf.axes:=by
    apply st.rowOrder.mem_iff.mpr
    exact List.mem_append.mpr ((List.mem_append.mp m).imp id (fun z=>Address.erase next k z))
  have back:i∈s.desk.shelf.axes ∧ H q.result.book i=H next i:=by
    have pay:H rest i=H next i:=by
      change next.p i-depthAt rest i=next.p i-depthAt next i
      rw [show depthAt rest i=depthAt next i from Station.eraseDepth run.zero i]
    obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=run.split.detail
    have prelive: i∈pre.desk.shelf.axes → i∈s.desk.shelf.axes:=
      fun m=>before _ ((app.escrow.layout.order.trans (app.table.part.symm.append_right _)).mem_iff.mp m)
    cases spent:q.result.spent with
    | false=>
      rw [(cold spent).1] at pos
      rw [(cold spent).2.1]
      exact ⟨prelive (app.corner.bound i (app.corner.book.candidate pos)),pay⟩
    | true=>
      obtain ⟨_,stem,fr,front,book,_⟩:=hot spent
      rw [front] at pos
      have cand:=foldAxis (s:=pre.desk.s) (c:=conduit r xs) (t:=t) (d:=d) pos
      have on:=app.corner.bound i (cand.elim id (fun p=>app.corner.book.candidate p))
      rw [book,oldHeight _ fr on]
      exact ⟨prelive on,pay⟩
  obtain ⟨flag,plus⟩:=st.flag run.mature.1 run.mature.2.1
  have group:s.desk.s.g.block i=s.desk.s.g.block (RebuildMove.bud st.board.w k):=by
    apply Classical.byContradiction
    intro bad
    exact off ((outside run evt same fresh i back.1 bad).2.symm.trans pos)
  have on: w.sets k i=true:=(st.tagAll run.mature.1 run.mature.2.1 back.1).mpr
    ⟨group,by intro eq;subst i;exact off plus⟩
  have own:=(congrArg s.mark group).trans flag
  have tag:=(congrArg s.mark (st.escrow.toNetwork.atKey run.mature.1 on)).trans own
  refine ⟨back.1,_,own,plus,?_⟩
  rw [back.2,show H next i=_ from innerHeight st.ports st.escrow.toNetwork run.mature.1 tag on δ,plus]
  simp only [ParityGuard.move];grind only

#print axioms opening
end WordOrbit.Raw.Birth
