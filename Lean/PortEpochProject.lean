import PortEpochRadix

/-! Decode just the selected real lines at a contact. There is no
scan of the dummy cut list nested inside a page's real-label list. -/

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

def raw (u : Input F P) (i : Nat) := decide (i∈ends (graph u))
abbrev direct (u : Input F P) (i : Nat) := [i].filter (raw u)

theorem project (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (use : InPlay s.desk i)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : i≠b) :
    ((indexWords s w storage i).filter (raw u)).Perm (real sc u s w i) ∧
      0<(indexWords s w storage i).length := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  have key:=lib.member _ _ use mb ne _ m hit
  obtain ⟨vol,occ,axis⟩:=lib.stored _ m _ key
  have a : Slice u s w (locate s w i) (indexWords s w storage i) := Slice.ofVolume vol axis
  obtain ⟨_,mat,_⟩:=vol.only
  have perm:=a.realPerm v.base m d v.even v.free vol.here mat
  have nd:=(List.nodup_append.mp ((a.paired v.base m).nodup_iff.mp a.nd)).1
  refine ⟨List.Perm.trans ?_ perm,List.length_pos_of_mem vol.here⟩
  apply ParityInitBest.rearrange ((List.nodup_cons.mp a.nd).2.filter _) nd
  intro x
  rw [List.mem_filter,raw,decide_eq_true_eq]
  exact ⟨fun z=>Slice.mem_reals.mpr ⟨z.2,List.mem_cons_of_mem _ z.1⟩,
    fun z=>⟨a.realCount v.base m z,(Slice.mem_reals.mp z).1⟩⟩

def selectedReal (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (q : Key) : List Nat :=
  let i:=q.2
  let tag:=s.mark (s.desk.s.g.block i)
  if q.1 then
    let z:=s.desk.s.entry i
    if tag=some i then real sc u s w z else direct u z
  else
    match tag with
    | none => direct u i
    | some b => if b=i then direct u i else real sc u s w i

structure Allowed (s : Frontline F P) (q : Key) : Prop where
  sender : s.desk.s.g.role q.2=.plus
  gate : q.1=true → ∃r,s.desk.s.prev (s.desk.s.g.block q.2)=some r

theorem active (v : Harvest.Present sc u s w) (send : s.desk.s.g.role i=.plus)
    (mem : q∈armKeys s.desk i) : Allowed s q := by
  let run:=v.base.armed.ready.live
  have way:= (generated run.family send).2
  unfold armKeys at mem
  rw [run.trackRead send] at mem
  rcases List.mem_cons.mp mem with rfl | z
  · exact ⟨ParitySenderTrack.start way,fun e=>by cases e⟩
  obtain ⟨x,m,h⟩:=List.mem_flatMap.mp z
  have good := pointOn way m
  obtain ⟨r,pre,_⟩:=prior way (List.mem_map_of_mem m)
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨good,fun _=>⟨r,pre⟩⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨good,fun e=>by cases e⟩

theorem permitted (a : h.Contact sc u) (mem : q∈keys h) : Allowed h.front q := by
  have roots:=(a.phase.base.armed.ready.live.found a.collision).1
  rcases List.mem_append.mp mem with l|r
  · exact active a.phase roots.2.1 l
  exact active a.phase roots.2.2 r

theorem page_ok (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (ok : Allowed s q) :
    let D := signedNotes s.desk s.mark (indexWords s w storage)
    ((page D q).filter (raw u)).Perm (selectedReal sc u s w q) ∧ 0<(page D q).length := by
  have g:=v.base.armed.ready.live.book
  rcases q with ⟨mode,i⟩
  have send : s.desk.s.g.role i=.plus:=ok.sender
  cases mode
  · cases mb : s.mark (s.desk.s.g.block i) with
    | none =>
      simp only [page,signedNotes,selectedReal,mb,Bool.false_eq_true,ite_false]
      exact ⟨.refl _,Nat.succ_pos 0⟩
    | some b =>
      by_cases ne : b=i
      · subst b
        simp only [page,signedNotes,selectedReal,mb,Bool.false_eq_true,↓reduceIte]
        exact ⟨.refl _,Nat.succ_pos 0⟩
      simpa [page,signedNotes,selectedReal,mb,ne] using
        project v d lib (.inl (g.candidate send)) mb (Ne.symm ne)
  obtain ⟨r,prev⟩:=ok.gate rfl
  by_cases mb : s.mark (s.desk.s.g.block i)=some i
  · have enter:=g.entrance send prev
    have rev := (congrArg s.mark enter.2).trans mb
    simpa [page,signedNotes,selectedReal,mb] using
      project (i:=s.desk.s.entry i) v d lib (.inl enter.1) rev (v.base.entryDistinct send prev)
  simp only [page,signedNotes,selectedReal,mb,ite_true,ite_false]
  exact ⟨.refl _,Nat.succ_pos 0⟩

#print axioms project
#print axioms page_ok
#print axioms permitted
end PortEpoch.Physical.Sparse
