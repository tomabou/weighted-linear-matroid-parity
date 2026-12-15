import WordGaugePacked
/-! Range proof for actual source steps. A raw Debit.join may choose arbitrary labels; the deterministic interpreter uses the first two labels after the old high-water mark. -/
namespace WordOrbit.Packed
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open ParityBud (ends)
theorem grow (w : Books P) (A : Desk F P) (cut : Cutout) (t d : Nat) :
    ends (w.folder A cut t d).ds ⊆ t::d::ends w.ds := by
  unfold Books.folder
  cases e : A.s.before cut with
  | none => exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | some r =>
    have f : Desk.spare w.cs∉w.cs := fun m => Nat.lt_irrefl _ (Desk.spareGt m)
    dsimp only
    rw [Books.axesAt f]
    intro i m
    simp only [List.mem_cons] at m ⊢
    unfold joint at m
    split at m
    · change i∈t::d::ends w.ds at m;simpa only [List.mem_cons] using m
    change i∈d::t::ends w.ds at m;grind

theorem touched (w : Books P) (s : Frontline F P) :
    ends (w.next s).ds ⊆ s.desk.vacant::(s.desk.vacant+1)::ends w.ds := by
  unfold Books.next
  cases s.desk.meet with
  | none => exact fun _ h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | some p =>
    unfold Books.fuse;dsimp only
    cases s.desk.route s.mark (s.desk.indexedFork p.1 p.2) with
    | fuse => exact grow _ _ _ _ _
    | scrub | swing => exact fun _ h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem smallStep (tr : Tracked u x D) (busy : 0<x.debt u) (e : a.step=some y) :
    ends y.book.ds ⊆ x.stamp::(x.stamp+1)::ends x.book.ds := by
  cases ed : x.line.next with
  | some z =>
    rw [a.stepEdit ed] at e;cases Option.some.inj e
    exact touched _ _
  | none =>
    cases m : x.line.desk.meet with
    | some p => rw [a.stepDone ed m] at e;contradiction
    | none =>
      have closed := a.silence ed m
      obtain ⟨_,act⟩:=tr
      obtain ⟨trail,_,_,_,_,_,cleared,basis,_⟩:=a.state.preparation act a.shield closed
      have prior:=a.before closed
      have busy' : 0<x.pre.debt u := by
        unfold Sheet.debt
        change 0<ParityDefect.defect (Sweeper.sweep x.line).desk.shelf.B (graph u)
        rw [basis];exact busy
      obtain ⟨δ,evt⟩:=prior.state.choose busy' cleared
      rw [a.stepClosed ed closed evt.timed] at e
      unfold Ready.apply at e
      by_cases cap:x.pre.cap=some (δ+δ)
      · rw [ite_eq_left cap] at e
        have names:=RoundState.freshQueue x.pre.line
        obtain ⟨k,q,old⟩:=prior.state.releaseFresh rfl cleared evt.timed evt.pos cap names
        have eq:(a.before closed).take δ=some q:=old.cash
        rw [eq,Option.map_some] at e;cases Option.some.inj e
        obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
        change ends q.result.book.ds ⊆ _
        have before : x.pre.stamp=x.stamp := by
          change Desk.spare (Sweeper.sweep x.line).desk.shelf.axes=_
          rw [trail.structural.2.2.2.1];rfl
        have weak := erase (x.book.tick x.pre.line.desk x.pre.line.mark δ) k
        cases spent : q.result.spent with
        | false =>
          rw [(cold spent).2.1]
          exact fun _ h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (weak h))
        | true =>
          rw [(hot spent).2.2.2.2.1,←before]
          apply List.Subset.trans (grow _ _ _ _ _)
          exact List.cons_subset_cons _ (List.cons_subset_cons _ weak)
      rw [ite_eq_right cap] at e
      cases Option.some.inj e
      exact fun _ h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

#print axioms smallStep
end WordOrbit.Packed
