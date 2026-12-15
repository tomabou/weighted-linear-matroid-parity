import WordGaugeRecord
import BoardChronicleMirrorEvent
namespace WordOrbit.Stamp
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

namespace Color
variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

theorem rear (re : Reach T sc u x) : Mirror x.line x.book x.routes := by
  obtain ⟨D,n,ord⟩:=re
  induction ord with
  | start ok _=>exact Mirror.empty rfl
  | move _ _ p ih=>exact ih.event p.event
  | @renew _ _ _ c _ _ _ _=>exact Mirror.next (Compact.ready (cycle c).1.restart)

theorem bare (a : s.desk.Resting sc (s.pool j) (s.desk.s.g.block j))
    (p : s.desk.Lone (s.desk.s.g.block j))
    (mi : i∈s.desk.shelf.axes) (same : s.desk.s.g.block i=s.desk.s.g.block j)
    (mj : (s.pool j).site j) :
    (s.pool j).site i ∧ ((s.pool j).send j i ↔ i≠j) := by
  obtain ⟨z,_,_,pair⟩:=p
  obtain ⟨k,mk⟩:=a.active
  obtain ⟨l,r⟩:=a.live _ (.inl rfl)
  obtain ⟨t,y⟩:=a.live _ (.inr mk)
  have e:=(pair i mi).mp same
  have f:=(pair _ l).mp r
  have g:=(pair _ t).mp y
  have ne:(s.pool j).stem≠k:=fun eq=>a.apart (eq.symm ▸ mk)
  have shape : i=(s.pool j).stem ∨ i=k:=by grind only
  have gj:=a.live _ mj
  have e₀:=(pair j gj.1).mp gj.2
  have shape₀ : j=(s.pool j).stem ∨ j=k:=by grind only
  have nt:=a.apart
  unfold Roster.site Roster.send
  grind only

def head (s : Frontline F P) (j : Nat) :=
  (s.mark (s.desk.s.g.block j)).getD j

theorem openRoster (a : RoundInvariant sc u s w routes storage)
    (mir : Mirror s w routes) (mj : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle)
    (mi : i∈s.desk.shelf.axes) (same : s.desk.s.g.block i=s.desk.s.g.block j) :
    ((s.pool j).site i ↔ s.desk.s.g.role i=.idle) ∧
    ((s.pool j).send j i ↔ s.desk.s.g.role i=.idle ∧
      (if j=head s j then i≠j else i=head s j)) := by
  have h:=a.mounted.st
  have quiet := h.armed.quiet j mj idle i
  obtain ⟨rest,site,act⟩:=h.armed.ready.rest j mj idle
  unfold head
  cases e : s.mark (s.desk.s.g.block j) with
  | none =>
    rw [e] at act
    obtain ⟨y,b⟩:=bare rest act mi same site
    simp only [Option.getD_none,ite_true,b]
    exact ⟨iff_of_true y (quiet y),by simp [quiet y]⟩
  | some d =>
    rw [e] at act
    have stem : d=(s.pool j).stem:=act.2
    obtain ⟨k,mk,which,_⟩:=h.ports.top _ _ e
    have off:=(h.escrow.marks _ _ e).2.2 _ mk
    have ne:=(h.escrow.own _ mk _ mk).mpr rfl
    have eq:d=w.stalk k:=by unfold Books.stalk;split <;> grind
    have both : s.desk.s.g.role i=.idle → (s.pool j).site i:=by
      intro ii
      by_cases id:i=d
      · exact .inl (id.trans stem)
      have tag:s.mark (s.desk.s.g.block i)=some d:=same.symm ▸ e
      have q:=a.prior.main.member i d (.inr ⟨mi,ii⟩) tag id k mk eq
      rcases mir i d mi tag id k mk eq q with can|ext
      · obtain ⟨x,sx,l⟩:=h.armed.ready.live.active _ can
        exact False.elim (h.armed.ready.live.idle _ mj idle _ sx (l.trans same))
      exact ext.2 j mj idle same.symm
    refine ⟨⟨quiet,both⟩,?_⟩
    have no :=rest.apart
    rw [Option.getD_some,stem]
    unfold Roster.send
    constructor
    · intro v
      have t : (s.pool j).site i:=Roster.visible (y:=j) v
      unfold Roster.site at t
      exact ⟨quiet t,by grind only⟩
    rintro ⟨v,z⟩
    have q:=both v
    unfold Roster.site at q
    grind only

#print axioms rear
#print axioms openRoster
end Color
end WordOrbit.Stamp
