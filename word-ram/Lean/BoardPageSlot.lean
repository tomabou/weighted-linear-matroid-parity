import BoardVolumeTarget
import BoardAtlasCore
import ParityConnectPad
/-! Physical slot facts for extending and removing interior dummy pairs. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false


def Mark (w : Books P) (j x : Nat) := x=(w.link j).1 ∨ x=(w.link j).2

theorem marks : Mark w j x ↔ x=w.stalk j ∨ x=tip w j := by
  unfold Mark Books.stalk tip
  split <;> grind

theorem outer : Mark w j (w.stalk j) := marks.mpr (.inl rfl)

theorem innerTip : Mark w j (tip w j) := marks.mpr (.inr rfl)

include h
theorem dummy (mj : j∈w.cs) (mx : Mark w j x) :
    x∈s.desk.shelf.D++s.desk.shelf.E := by
  rw [h.escrow.layout.1,h.escrow.layout.2,(split_dummy w.ds).mem_iff]
  exact ParityTight.ends_iff.mpr ⟨w.link j,List.mem_map_of_mem mj,mx⟩

theorem named (mx : x∈s.desk.shelf.D++s.desk.shelf.E) : ∃j∈w.cs,Mark w j x := by
  rw [h.escrow.layout.1,h.escrow.layout.2,(split_dummy w.ds).mem_iff] at mx
  obtain ⟨_,p,q⟩ := ParityTight.ends_iff.mp mx
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp p
  exact ⟨j,mj,q⟩

theorem part : (ends (graph u) ++ (s.desk.shelf.D++s.desk.shelf.E)).Nodup := by
  have g := h.armed.ready.table
  have a := (grouping s.desk.shelf.B s.desk.shelf.N
    s.desk.shelf.D s.desk.shelf.E).nodup_iff.mp g.sparse.1
  exact (g.part.append_right _).nodup_iff.mpr a

theorem noMark (mj : j∈w.cs) (mx : x∈ends (graph u)) : ¬Mark w j x :=
  fun hit=>(List.nodup_append.mp (part h)).2.2 _ mx _ (dummy h mj hit) rfl

theorem oneMark (mj : j∈w.cs) (ml : l∈w.cs) (aj : Mark w j x) (al : Mark w l x) : j=l := by
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp (part h)).2.1
  have rm : (w.link j).1∈s.desk.shelf.D ∧ (w.link j).2∈s.desk.shelf.E := by
    rw [h.escrow.layout.1,h.escrow.layout.2]
    have m : w.link j∈w.ds := List.mem_map_of_mem mj
    exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩
  have rn : (w.link l).1∈s.desk.shelf.D ∧ (w.link l).2∈s.desk.shelf.E := by
    rw [h.escrow.layout.1,h.escrow.layout.2]
    have m : w.link l∈w.ds := List.mem_map_of_mem ml
    exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩
  rw [h.escrow.layout.1,dr,Books.ds,List.map_map] at rd
  rw [h.escrow.layout.2,dc,Books.ds,List.map_map] at cd
  rcases aj with rfl|rfl <;> rcases al with e|e
  · exact Reopen.injection rd mj ml e
  · exact False.elim (ne _ rm.1 _ rn.2 e)
  · exact False.elim (ne _ rn.1 _ rm.2 e.symm)
  exact Reopen.injection cd mj ml e

include cab
theorem shell : Reopen.Shell u s.desk.shelf w :=
  ⟨h.armed.ready.table,h.escrow.layout,cab.top,h.escrow.own,h.escrow.real⟩

theorem docket : Docket w :=
  ⟨cab.top,h.escrow.unique,h.escrow.own,h.escrow.due⟩

omit cab h in
theorem selected (p : Slice u s w k L) (mj : j∈w.cs) (mx : Mark w j x) :
    x∈w.stalk k::L ↔ (w.link j).1∈w.stalk k::L := by
  rcases mx with rfl|rfl
  · rfl
  exact (p.saved j mj).1.symm

omit cab h in
theorem ownTip (p : Slice u s w k L) (mk : k∈w.cs) (d : Docket w) : tip w k∈L := by
  have f := (p.selected mk innerTip).mpr ((p.selected mk outer).mp List.mem_cons_self)
  exact (List.mem_cons.mp f).resolve_left (fun e=>
    Bool.false_ne_true ((d.both mk).2.1.symm.trans ((congrArg (w.sets k) e.symm).trans (d.both mk).1)))

#print axioms oneMark
end Slice
end PortChart.Exit
