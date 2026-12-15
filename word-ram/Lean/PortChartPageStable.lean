import PortChartPageMatrix

/-! A donor below the retained page occurs in its restricted minor.
A donor outside the page leaves its cells untouched. Thus arbitrary
accepted gauge visits preserve regularity on this same minor. -/
namespace PortChart.Exit.Page
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}

variable {g : Tray F} {r : Nat}

theorem edit (free : ParityRank.Free g.M X Y) (nd : Y.Nodup)
    (donor : if w.sets j (w.link j).1 then tip w j∈X else tip w j∈Y)
    (inside : w.sets j (tip w j)=true) (out : ∀x∈L,w.sets j x=false) (r : Nat) :
    ParityRank.Free (Gauge.run g w j r L).M X Y := by
  induction L generalizing g with
  | nil => exact free
  | cons x xs ih =>
    let z : Nat→Nat→F := fun _ _=>0
    have rep : Represents z [] [] [] X Y g.M z := ⟨free,by simp,by simp⟩
    have ne : x≠tip w j := fun e=>Bool.false_ne_true
      ((out _ List.mem_cons_self).symm.trans (e ▸ inside))
    exact ih (ParityInsertFlow.project rep nd (op w j r x) ⟨ne,donor⟩).pivot
      (fun _ m=>out _ (List.mem_cons_of_mem _ m))

theorem walk (v : Vault sc u g w) (mk : k∈w.cs) (free : ParityRank.Free g.M X Y)
    (nd : Y.Nodup) (inside : ∀x∈X++Y,w.sets k x=true)
    (donor : ∀j∈w.cs,Below w.sets j k →
      if w.sets j (w.link j).1 then tip w j∈X else tip w j∈Y)
    (pick : Pick F) (L : List Nat) : ParityRank.Free (traverse w pick g L).M X Y := by
  induction L generalizing g with
  | nil => exact free
  | cons j js ih =>
    apply ih (advance v pick j).vault
    unfold visit
    cases pick g j with
    | none => exact free
    | some r =>
      by_cases e : accepts g w j r=true
      · simp only [ite_eq_left e]
        have p := Gauge.test.mp e
        by_cases sub : Below w.sets j k
        · apply edit free nd (donor j p.key sub) (exclusive v p.key).2 _ r
          intro y m
          simpa only [Bool.not_eq_true'] using (List.mem_filter.mp m).2
        exact ParityShieldDet.restrict free (fun x mx y my=>
          (keeps v p mk sub).inside x y (inside x (List.mem_append_left _ mx))
            (inside y (List.mem_append_right _ my)))
      simpa only [ite_eq_right e] using free

variable (d : Sheet h k X Y)
include d

theorem Sheet.axes : X++Y⊆(rack h.board).axes := by
  intro i m
  exact (rackAxes h.board).symm.subset
    (List.mem_append.mpr ((List.mem_append.mp m).imp (fun t=>d.row t) (fun t=>d.col t)))

theorem Sheet.on : ∀i∈X++Y,(reserve h.board).sets k i=true := by
  intro i m
  exact (maskAxis h.board k (d.axes m)).trans (d.inner i m)

theorem Sheet.loaded : ∀i∈(rack h.board).D++(rack h.board).E,
    (reserve h.board).sets k i=true → i∈X++Y := by
  intro i m inner
  have live : i∈(rack h.board).axes :=
    List.mem_append.mpr ((List.mem_append.mp m).imp
      (List.mem_append_right _) (List.mem_append_right _))
  exact d.filled i (((List.reverse_perm h.board.dummyRows).append
    (List.reverse_perm h.board.dummyCols)).subset m) ((maskAxis h.board k live).symm.trans inner)

theorem Sheet.saved (a : h.Contact sc u) (mk : k∈h.board.new) (routes : Nat→List Nat) :
    ParityConnectJoin.Regular (post h routes).M X Y := by
  refine ⟨d.regular.nd,d.regular.size,?_⟩
  rw [postEq]
  apply walk a.vault (List.mem_reverse.mpr (List.mem_append_right _ mk)) d.regular.full
    (List.nodup_append.mp d.regular.nd).2.1 d.on
  intro j mj sub
  have place := endsOf a.vault mj
  have hit := sub _ (exclusive a.vault mj).2
  have row : ((reserve h.board).link j).1∈h.board.rows :=
    (rackRows h.board).subset (List.mem_append_right _ place.1)
  have col : ((reserve h.board).link j).2∈h.board.cols :=
    (rackCols h.board).subset (List.mem_append_right _ place.2)
  unfold tip at *
  split <;> rename_i test
  · rw [ite_eq_left test] at hit
    have top := d.loaded _ (List.mem_append_left _ place.1) hit
    exact (List.mem_append.mp top).resolve_right
      (fun m=>a.annotation.plan.post _ (d.col m) (List.mem_append_left _ row))
  rw [ite_eq_right test] at hit
  have bot := d.loaded _ (List.mem_append_right _ place.2) hit
  exact (List.mem_append.mp bot).resolve_left
    (fun m=>a.annotation.plan.post _ col (List.mem_append_left _ (d.row m)))

#print axioms edit
#print axioms walk
#print axioms Sheet.axes
#print axioms Sheet.on
#print axioms Sheet.loaded
#print axioms Sheet.saved
end PortChart.Exit.Page
