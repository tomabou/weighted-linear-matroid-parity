import BoardPageShoulder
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

variable (a : Frame sc u s w) (f : Fork a.ready.family x y c) (st : s.desk.s.before c=some r)


def Anchor (s : Frontline F P) (c : Cutout) (i : Nat) :=
  s.desk.s.keep c i ∨ (c.i=c.j ∧ i=s.desk.s.mouth c)

include a
theorem notMark (mj : j∈w.cs) (mi : i∈ends (graph u)) (slot : Slice.Mark w j i) : False := by
  have live : i∈s.desk.shelf.D++s.desk.shelf.E := by
    rw [a.net.layout.1,a.net.layout.2,(split_dummy w.ds).mem_iff]
    exact ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem mj,slot⟩
  have g := a.table
  have nd := (grouping s.desk.shelf.B s.desk.shelf.N
    s.desk.shelf.D s.desk.shelf.E).nodup_iff.mp g.sparse.1
  exact (List.nodup_append.mp nd).2.2 _ (g.part.subset mi) _ live rfl

include f st
theorem anchored (mi : i∈ends (graph u)) (on : s.desk.s.activeKey c (s.desk.s.g.block i)) :
    Anchor s c i ∨ ∃j∈w.cs,w.sets j i=true ∧
      ∃l,w.sets j l=true ∧ Anchor s c l := by
  obtain ⟨z,plus,eq⟩ := f.points on
  have ax := Desk.realAxis (a.table.part.subset mi)
  have pr : ∃l,s.desk.s.prev (s.desk.s.g.block z)=some l := by
    cases m : s.desk.s.prev (s.desk.s.g.block z) with
    | some l => exact ⟨l,rfl⟩
    | none =>
      rw [eq] at m
      have b : s.desk.s.before c=none := (f.chamber on m).2.2
      exact False.elim (Option.some_ne_none r (st.symm.trans b))
  obtain ⟨l,pr⟩ := pr
  have entry := a.ready.book.entrance plus pr
  have onZ : s.desk.s.activeKey c (s.desk.s.g.block z) := eq.symm ▸ on
  cases mark : s.mark (s.desk.s.g.block z) with
  | none =>
    left
    have active : s.desk.s.candidate i=true := by
      rcases (a.two z l plus pr mark _ ax).mp eq.symm with rfl|rfl
      · exact entry.1
      exact a.ready.book.candidate plus
    exact demoted a f st active on (by rw [←eq,mark];simp)
  | some b =>
    right
    obtain ⟨j,mj,slot,mem⟩ := a.ports.top _ _ mark
    have ne : i≠b := by
      rintro rfl;exact notMark a mj mi slot
    refine ⟨j,mj,(mem _ ax).mpr ⟨eq.symm,ne⟩,?_⟩
    by_cases same : z=b
    · subst b
      have odd : s.desk.s.entry z≠z := fun same=>
        (a.ready.book.parent _ _ plus pr).2.2.1
          (show s.desk.s.g.role (s.desk.s.entry z)=.plus by rw [same,plus])
      exact ⟨_,(mem _ (a.ready.bound _ entry.1)).mpr ⟨entry.2,odd⟩,
        demoted a f st entry.1 (entry.2.symm ▸ onZ)
          (by rw [entry.2,mark];exact fun e=>odd (Option.some.inj e.symm))⟩
    exact ⟨z,(mem _ (a.ready.live plus)).mpr ⟨rfl,same⟩,
      demoted a f st (a.ready.book.candidate plus) onZ
        (by rw [mark];exact fun e=>same (Option.some.inj e.symm))⟩

end Archive

#print axioms Archive.anchored
end PortChart.Exit
