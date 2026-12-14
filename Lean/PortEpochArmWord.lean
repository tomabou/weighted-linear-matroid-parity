import PortEpochBand
/-! The physical arm is read backwards. Radix extraction is descending rather
than ascending. Both permutations are accepted by the fixed mask consumer. -/

namespace PortEpoch.Physical.Sparse
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine.Executable (Desk Diary Frontline pointOn)
open PortChart.Exit
open PortChart.Exit.Reopen.Gauge (Docket)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {i b k j r : Nat} {q : Key} {L : List Nat} {qs : List Key}

open ParityBud (ends)
open ParitySenderTrack (generated)
open ParityGrowthFork (prior)

open PortController (grand fullLabels totalColumns)
open PortEpoch.Physical.Reader (labels)

def chain (a : Desk F P) (i : Nat) := (a.trackAt i).1::(a.trackAt i).2

def visit (sc : Scalars P) (u : Input F P) (a : Desk F P) (i : Nat) :=
  let e:=a.s.entry i
  if a.s.prev (a.s.g.block i)=none then [i]
  else if raw u e && raw u i then [e,i]
  else labels sc (grand u) ((a.s.g.h i).aux+(a.s.g.h e).aux + ((a.s.g.h i).aux+(a.s.g.h e).aux))

def armWord (sc : Scalars P) (u : Input F P) (a : Desk F P) (i : Nat) :=
  (chain a i).reverse.flatMap (visit sc u a)

def hot (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  armWord sc u h.front.desk h.v ++ armWord sc u h.front.desk h.z

theorem raw_iff (ev : u.m%2=0) (i : Nat) : raw u i=true ↔ i<2*grand u := by
  rw [raw,decide_eq_true_eq,graph,fullLabels u ev,←totalColumns u ev,List.mem_range]

theorem slotWord (v : Harvest.Present sc u s w)
    (si : s.desk.s.g.role i=.plus) (gate : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    (visit sc u s.desk i).Perm
      (selectedReal sc u s w (true,i)++selectedReal sc u s w (false,i)) := by
  rw [payload_ok v si gate]
  simp only [visit,gate,reduceCtorEq,↓reduceIte,payload]
  split
  · exact .refl _
  unfold digits
  exact ParityLayout.ends_perm ((List.reverse_perm _).symm.map _)

theorem backward (v : Harvest.Present sc u s w) (si : s.desk.s.g.role i=.plus) :
    (armWord sc u s.desk i).Perm
      ((armKeys s.desk i).flatMap (selectedReal sc u s w)) := by
  apply (List.Perm.flatMap_right _ (List.reverse_perm (chain s.desk i))).trans
  let run:=v.base.armed.ready.live
  obtain ⟨root,path⟩:=generated run.family si
  unfold chain armKeys
  rw [run.trackRead si]
  simp only [List.flatMap_cons,List.flatMap_assoc,
    List.flatMap_nil,List.append_nil,direct_ok v (ParitySenderTrack.start path) root]
  have first : visit sc u s.desk (ParitySenderTrack.track run.family i).1=
      [(ParitySenderTrack.track run.family i).1] := by
    unfold visit;dsimp only
    exact ite_eq_left root
  rw [first]
  apply List.Perm.append_left
  have call (L : List Nat) (m : L⊆(ParitySenderTrack.track run.family i).2) :
      (L.flatMap (visit sc u s.desk)).Perm
        (L.flatMap (fun j=>selectedReal sc u s w (true,j)++selectedReal sc u s w (false,j))) := by
    induction L with
    | nil => exact .refl _
    | cons j L ih =>
      have mem:=m List.mem_cons_self
      obtain ⟨r,pre,_⟩:=prior path (List.mem_map_of_mem mem)
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (slotWord v (pointOn path mem) pre).append (ih (fun _ p=>m (List.mem_cons_of_mem _ p)))
  exact call _ (fun _ p=>p)

theorem hot_ok (a : h.Contact sc u) :
    (hot sc u h).Perm (reals sc u h) := by
  have found:=(a.phase.base.armed.ready.live.found a.collision).1
  rw [reals,keys,List.flatMap_append]
  exact (backward a.phase found.2.1).append (backward a.phase found.2.2)

#print axioms raw_iff
#print axioms hot_ok
end PortEpoch.Physical.Sparse
