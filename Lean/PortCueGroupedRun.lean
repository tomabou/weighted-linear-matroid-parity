import PortCueGroups
import PortCueFee
import PortCueShuffle

namespace PortCue
open Lean.Grind FiveStore
open PortChart.Exit.Sweeper
open ForestLine.Executable (Frontline)
open ParityCode ParityPrice
open FiveRoundsWork (Batch Visits)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {f : Frontline F P} {w : PortChart.Exit.Books P}
  {N : Nat} {s z : Store F} {es cs dsC : List Cue} {bs : List Batch} {ds : List Nat}

theorem splitPlays (play : Plays N s (es++cs) z) :
    ∃ mid,Plays N s es mid ∧ Plays N mid cs z := by
  induction es generalizing s with
  | nil => exact ⟨s,.stop s,play⟩
  | cons e es ih =>
    cases play with
    | fire legal step rest =>
      obtain ⟨mid,a,b⟩ := ih rest
      exact ⟨mid,.fire legal step a,b⟩

theorem grouped (play : Plays N s (flatten bs) z)
    (nonempty : ∀ b∈bs,b.body≠[]) :
    run s (bs.map (opcode F))=some z := by
  induction bs generalizing s with
  | nil =>
    cases play
    rfl
  | cons b bs ih =>
    obtain ⟨mid,head,tail⟩ := splitPlays play
    have first : step s (opcode F b)=some mid := by
      cases e : b.body with
      | nil => exact False.elim (nonempty _ List.mem_cons_self e)
      | cons i H =>
        unfold opcode
        rw [e]
        exact replay (by simpa only [e] using head)
    have rest := ih tail (fun _ m=>nonempty _ (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,FiveStore.run,first,Option.bind_some,rest]

theorem allLegal (play : Plays N s es z) : ∀ e∈es,e.Legal N := by
  induction play with
  | stop => simp
  | fire g _ _ ih =>
    intro e me
    rcases List.mem_cons.mp me with rfl|later
    · exact g
    exact ih e later

structure CutOrder (f : Frontline F P) (es : List Cue) (ds : List Nat) : Prop where
  distinct : ds.Nodup
  covered : ∀ e∈es,e.donor∈ds
  real : ∀ d∈ds,∃ e∈es,e.donor=d
  depth : ds.Pairwise (fun a b=>lane f a≤lane f b)

theorem groupBodies (p : CutOrder f es ds) : ∀ b∈packets ds es,b.body≠[] := by
  intro b mb
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp mb
  obtain ⟨e,me,ed⟩ := p.real d md
  have hit : e.target∈(packet d es).body := List.mem_map.mpr ⟨e,inOwned.mpr ⟨me,ed⟩,rfl⟩
  exact fun eq=>List.not_mem_nil (eq ▸ hit)


theorem groupVisits {owner : Nat→Nat}
    (legal : ∀ e∈es,e.Legal N) (p : CutOrder f es ds)
    (unique : (es.map Cue.target).Nodup)
    (ne : ∀e∈es,e.target≠e.donor)
    (near : ∀e∈es,owner e.target=owner e.donor)
    (one : ∀a∈ds,∀b∈ds,owner a=owner b→a=b) :
    Visits N owner [] (packets ds es) := by
  have job (d : Nat) (md : d∈ds) :
      (∀ j∈d::(packet d es).body,j<N) ∧
      (∀ j∈(packet d es).body,owner j=owner d) ∧
      (d::(packet d es).body).Nodup := by
    obtain ⟨e,me,ed⟩ := p.real _ md
    have extract (j : Nat) (mj : j∈(packet d es).body) :
        ∃ a∈es,a.donor=d ∧ a.target=j := by
      obtain ⟨a,ma,eq⟩ := List.mem_map.mp mj
      exact ⟨a,(inOwned.mp ma).1,(inOwned.mp ma).2,eq⟩
    refine ⟨?_,?_,List.nodup_cons.mpr ⟨?_,?_⟩⟩
    · intro j mj
      rcases List.mem_cons.mp mj with rfl|m
      · exact ed ▸ (legal _ me).1
      obtain ⟨a,ma,_,eq⟩ := extract _ m
      exact eq ▸ (legal _ ma).2.2
    · intro j mj
      obtain ⟨a,ma,ea,eq⟩ := extract _ mj
      exact eq ▸ (ea ▸ near _ ma)
    · intro m
      obtain ⟨a,ma,ea,eq⟩ := extract _ m
      exact ne _ ma (eq.trans ea.symm)
    change ((owned d es).map Cue.target).Nodup
    exact unique.sublist ((List.filter_sublist).map _)
  have induct (xs ys : List Nat) (sy : ys⊆ds) (sx : xs⊆ds) (nd : (xs++ys).Nodup) :
      Visits N owner (xs.map owner) (packets ys es) := by
    induction ys generalizing xs with
    | nil => exact .nil _
    | cons y ys ih =>
      have my := sy List.mem_cons_self
      have ods := List.nodup_append.mp nd
      have free : owner y∉xs.map owner := by
        intro m
        obtain ⟨a,ma,e⟩ := List.mem_map.mp m
        have eq := one _ (sx ma) _ my e
        exact ods.2.2 y (eq ▸ ma) y List.mem_cons_self rfl
      obtain ⟨range,wb,once⟩ := job _ my
      apply Visits.next (b:=packet y es) free range wb once
      have tail := ih (y::xs) (fun _ m=>sy (List.mem_cons_of_mem _ m)) ?_ ?_
      · exact tail
      · intro d md
        exact (List.mem_cons.mp md).elim (fun h=>h.symm ▸ my) (fun h=>sx h)
      have perm : ((y::xs)++ys).Perm (xs++y::ys) := List.perm_middle.symm
      exact perm.nodup_iff.mpr nd
  exact induct [] ds (List.Subset.refl _) (List.nil_subset _) p.distinct

#print axioms grouped
#print axioms groupVisits
end PortCue
