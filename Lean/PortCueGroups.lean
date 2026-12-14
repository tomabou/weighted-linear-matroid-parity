import PortCueBook

/-! Finite owner partition of legal cue words. Its flattened stream
is a permutation of the real cue stream, not an oracle or a
different set of numerical operations. -/
namespace PortCue
open Lean.Grind FiveStore PortChart.Exit.Sweeper
open FiveRoundsWork (Batch Visits)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6400

def owned (d : Nat) (es : List Cue) := es.filter (fun e=>e.donor==d)

theorem inOwned {e : Cue} {d : Nat} {es : List Cue} :
    e∈owned d es ↔ e∈es ∧ e.donor=d := by
  simp [owned]

def packet (d : Nat) (es : List Cue) : Batch :=
  let q := (owned d es).headD ⟨false,d,0,0⟩
  ⟨!q.column,q.stem,d,(owned d es).map Cue.target⟩

def packets (ds : List Nat) (es : List Cue) : List Batch := ds.map (fun d=>packet d es)

def flatten (bs : List Batch) : List Cue :=
  bs.flatMap fun b=>writes (!b.row) b.d b.r b.body

theorem bucket (same : ∀ a∈es,∀ b∈es,a.donor=b.donor→a.stem=b.stem ∧ a.column=b.column)
    (d : Nat) : flatten [packet d es]=owned d es := by
  have inner : (owned d es) ⊆ es := fun _ m=>(inOwned.mp m).1
  cases shape : owned d es with
  | nil =>
    simp [flatten,packet,shape,writes]
  | cons a as =>
    have aIn : a∈owned d es := shape.symm ▸ List.mem_cons_self
    have fixed (x : Cue) (m : x∈owned d es) :
        (Cue.mk a.column d a.stem x.target)=x := by
      have eq := same a (inner aIn) x (inner m) ((inOwned.mp aIn).2.trans (inOwned.mp m).2.symm)
      cases x
      simp only [Cue.mk.injEq]
      exact ⟨eq.2,(inOwned.mp m).2.symm,eq.1,True.intro⟩
    simp only [flatten,packet,shape,List.headD_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Bool.not_not,writes,List.map_map]
    rw [←shape]
    calc
      _ = (owned d es).map id := List.map_congr_left fixed
      _ = _ := List.map_id _

theorem partition {ds : List Nat} {es : List Cue} (nd : ds.Nodup)
    (cover : ∀ e∈es, e.donor∈ds) :
    (ds.flatMap fun d=>owned d es).Perm es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => exact .nil
    | cons e es => exact False.elim (List.not_mem_nil (cover e List.mem_cons_self))
  | cons d ds ih =>
    have next : ∀e∈es.filter (fun a=>!(a.donor==d)),e.donor∈ds := by
      intro e h
      obtain ⟨m,off⟩ := List.mem_filter.mp h
      exact (List.mem_cons.mp (cover e m)).resolve_left (by simpa using off)
    have each (j : Nat) (mj : j∈ds) :
        owned j es=owned j (es.filter (fun a=>!(a.donor==d))) := by
      unfold owned
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases p : e.donor==j
      · have hit : e.donor=j := by simpa using p
        have no : j≠d := fun q=>(List.nodup_cons.mp nd).1 (q ▸ mj)
        simp [hit,no]
      have no : (e.donor==j)=false := Bool.eq_false_iff.mpr p
      simp [no]
    have mapSame (ls : List Nat) (f g : Nat→List Cue) (same : ∀x∈ls,f x=g x) :
        ls.flatMap f=ls.flatMap g := by
      induction ls with
      | nil => rfl
      | cons a as ih =>
        rw [List.flatMap_cons,List.flatMap_cons,same _ List.mem_cons_self,
          ih (fun _ m=>same _ (List.mem_cons_of_mem _ m))]
    have sameMap := mapSame ds _ _ each
    rw [List.flatMap_cons,sameMap]
    change (es.filter (fun a=>a.donor==d) ++ _).Perm es
    exact ((ih (List.nodup_cons.mp nd).2 next).append_left _).trans
      (ParityLayout.filter_split es (fun a=>a.donor==d)).symm

theorem flattenPerm {es : List Cue} {ds : List Nat}
    (nd : ds.Nodup) (cover : ∀ e∈es,e.donor∈ds)
    (same : ∀ a∈es,∀ b∈es,a.donor=b.donor→a.stem=b.stem ∧ a.column=b.column) :
    (flatten (packets ds es)).Perm es := by
  have eq : ∀ds,flatten (packets ds es)=ds.flatMap (fun d=>owned d es) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have split : flatten (packets (d::ds) es) = flatten [packet d es]++flatten (packets ds es) := by
        simp [flatten,packets]
      rw [split,bucket same,ih,List.flatMap_cons]
  rw [eq ds]
  exact partition nd cover

#print axioms partition
end PortCue
