import WordGaugeStamp
import WordAuditPairCascade
namespace WordAudit.Room
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordOrbit WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open PortBill (physical)


open BoardWalk BoardCalendar
variable {B t r l p e g:Nat} {z₀:Book P} {q:Tiles} {f:Cutout}

def All (N B:Nat) (s:Book P):=∀i<N,s.g.block i<B

theorem fresh (ids:∀k∈w.cs,k<N) (low:i<N): Reopen.block u w i<grand u+N:=by
  unfold Reopen.block
  split
  next k h =>
    have m:=ids k (List.mem_of_find?_eq_some h)
    omega
  omega

theorem All.spare {A:Desk F P} (v:All N B A.s) (range:∀i∈A.shelf.axes,i<N):
    Desk.spare (A.shelf.axes.map A.s.g.block)≤B:=by
  apply Packed.spare
  intro i m
  obtain ⟨j,mj,rfl⟩:=List.mem_map.mp m
  exact v _ (range _ mj)

theorem All.fold (bound:All N B z₀) (lead:z₀.tipKey f<B): All N B (z₀.fold f t d):=by
  intro i hi
  change (if i=t ∨ i=d then z₀.tipKey f else f.fuse z₀.g.block i)<B
  unfold Cutout.fuse
  split
  · exact lead
  split
  · exact lead
  exact bound i hi

theorem All.fuse (a:Ready sc u x) (v:All N B x.line.desk.s)
    (range:∀i∈axes x,i<N) (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j):
    All N B (x.line.fuseAt i j t d).desk.s:=by
  have h:=a.state.mounted.st.armed.ready.live
  have cut:=h.forkRead hit same
  obtain ⟨z,plus,eq⟩:=cut.points cut.leader
  have key:x.line.desk.s.tipKey (x.line.desk.indexedFork i j)<B:=by
    unfold Book.tipKey; rw [←eq]; exact v z (range _ (h.live plus))
  let F₁:=x.line.desk.indexedFork i j
  change All N B (((x.line.desk.route x.line.mark F₁).apply x.line.desk F₁ t d).s)
  cases x.line.desk.route x.line.mark F₁ with
  | fuse=>exact v.fold key
  | swing|scrub=>exact v

theorem All.edit (a:Ready sc u x) (v:All N B x.line.desk.s)
    (range:∀i∈axes x,i<N) (hit:x.line.next=some s): All N B s.desk.s:=by
  unfold Frontline.next at hit
  cases h:x.line.desk.meet with
  | some ij=>
    obtain ⟨i,j⟩:=ij
    rw [h] at hit
    dsimp only at hit
    split at hit
    next same=>
      cases Option.some.inj hit
      rw [←Frontline.sameFuse]
      exact v.fuse a range h same
    contradiction
  | none=>
    rw [h] at hit
    cases g:x.line.desk.discover with
    | none=>rw [g] at hit;contradiction
    | some ij=>
      obtain ⟨i,j⟩:=ij
      rw [g] at hit;cases Option.some.inj hit
      exact v

#print axioms All.edit
end WordAudit.Room
