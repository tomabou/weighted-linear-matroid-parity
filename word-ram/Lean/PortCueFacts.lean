import PortArmSwept
/-! Directed dependencies and exact owner information for all
physical descriptors of the canonical pass. -/
namespace PortCue
open Lean.Grind ParityCode
open PortChart.Exit (Station Books)
open PortChart.Exit.Sweeper (Cue Plays order deck lane stage card axisCol stageEq scheduling)
open ForestLine.Executable (Frontline Desk Book)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} {f : Frontline F P} {e a b : Cue} {es : List Cue}
  {u : Input F P} {w : Books P} {xs : List Nat} {i j k N : Nat}

structure Facts (f : Frontline F P) (es : List Cue) : Prop where
  unique : (es.map Cue.target).Nodup
  block : ∀ e∈es, f.desk.s.g.block e.donor=f.desk.s.g.block e.target
  equiv : ∀ a∈es,∀ b∈es,a.donor=b.donor→a.stem=b.stem ∧ a.column=b.column
  up : ∀ e∈es,lane f e.stem<lane f e.target
  sorted : es.Pairwise (fun i j=>lane f i.target≤lane f j.target)
  roles : ∀ e∈es,f.desk.s.g.role e.donor≠.plus ∧ f.desk.s.g.role e.target=.plus

theorem deckTargets (f : Frontline F P) (xs : List Nat) :
    ((deck f xs).map Cue.target).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    rw [deck]
    cases stage f i with
    | none => exact .cons i ih
    | some r => exact .cons_cons i ih

theorem cardMem (m : e∈deck f xs) :
    e=card f e.target e.stem ∧ stage f e.target=some e.stem := by
  induction xs with
  | nil => simp [deck] at m
  | cons i xs ih =>
    rw [deck] at m
    cases q : stage f i with
    | none => rw [q] at m; exact ih m
    | some r =>
      rw [q] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨rfl,q⟩
      exact ih m

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

theorem geometry (h : Station sc u f w) (m : e∈deck f xs) :
    f.desk.s.g.block e.donor=f.desk.s.g.block e.target ∧
      f.desk.s.prev (f.desk.s.g.block e.donor)=some e.stem ∧
      e.column=(!f.desk.s.g.pos e.donor) ∧ lane f e.stem<lane f e.target ∧
      f.desk.s.g.role e.donor≠.plus ∧ f.desk.s.g.role e.target=.plus := by
  obtain ⟨a,b⟩ := cardMem m
  obtain ⟨⟨p,r,_⟩,_⟩ := stageEq.mp b
  have live := h.armed.ready.live
  have par := live.book.parent _ _ p r
  have donor : e.donor=f.desk.s.entry e.target := congrArg Cue.donor a
  have co : e.column=axisCol f e.target := congrArg Cue.column a
  have eq := (live.book.entrance p r).2
  rw [donor]
  exact ⟨eq,eq.symm ▸ r,co,par.2.1,par.2.2.1,p⟩

theorem facts (h : Station sc u f w) : Facts f (deck f (order f)) := by
  obtain ⟨sorted,perm⟩ := scheduling f
  have sub := deckTargets f (order f)
  have un := perm.nodup_iff.mpr h.armed.ready.live.sparse.1
  refine ⟨un.sublist sub,fun _ m=>(geometry h m).1,?_,
    fun _ m=>(geometry h m).2.2.2.1,?_,fun _ m=>(geometry h m).2.2.2.2⟩
  · intro a ma b mb eq
    have i := (geometry h ma).2
    have j := (geometry h mb).2
    exact ⟨Option.some.inj (i.1.symm.trans (by rw [eq];exact j.1)),
      i.2.1.trans (by rw [eq];exact j.2.1.symm)⟩
  have accepted := sorted.sublist sub
  rw [List.pairwise_map] at accepted
  exact accepted

#print axioms deckTargets
#print axioms cardMem
#print axioms geometry
#print axioms facts

end PortCue
