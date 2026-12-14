import PortEpochProject

/-! The key economy: all requested real labels are first concatenated.
One cut pass against their union recovers every selected dummy pair.
There is no Cartesian product of requests × cuts × real labels. -/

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

def reals (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  (keys h).flatMap (selectedReal sc u h.front h.ledger)

def hitCuts (w : Books P) (R : List Nat) := w.cs.filter (fun k=>R.any (w.sets k))

def expand (w : Books P) (R : List Nat) :=
  let cuts := hitCuts w R
  R ++ (cuts.map (fun k=>(w.link k).1) ++ cuts.map (fun k=>(w.link k).2))

def render (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  expand h.ledger (reals sc u h)

theorem request (a : h.Contact sc u) (lib : Library u h.front h.ledger routes storage)
    (writable : h.diary=signedNotes h.front.desk h.front.mark
      (indexWords h.front h.ledger storage)) :
    (h.walk.filter (raw u)).Perm (reals sc u h) ∧ (keys h).length≤h.walk.length := by
  have run (A : List Key) (sub : A⊆keys h) :
      ((A.flatMap (page h.diary)).filter (raw u)).Perm
        (A.flatMap (selectedReal sc u h.front h.ledger)) ∧
      A.length≤(A.flatMap (page h.diary)).length := by
    induction A with
    | nil => exact ⟨.refl _,Nat.le_refl _⟩
    | cons q A ih =>
      obtain ⟨tail,m⟩:=ih (fun _ k=>sub (List.mem_cons_of_mem _ k))
      have pg : ((page h.diary q).filter (raw u)).Perm (selectedReal sc u h.front h.ledger q) ∧
          0<(page h.diary q).length := by
        rw [writable]
        exact page_ok a.phase (Docket.originalContact a) lib
          (permitted a (sub List.mem_cons_self))
      rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,List.length_cons,List.length_append]
      exact ⟨pg.1.append tail,by have :=pg.2;omega⟩
  rw [←selected h]
  exact run _ (fun _ m=>m)

theorem rearrange (a : h.Contact sc u) :
    (h.walk.filter (raw u)).Perm (h.board.R++h.board.Z) := by
  have nd:=a.exact.2.2.1.nodup_iff.mpr a.exact.2.2.2.1
  have ordered := ParityLayout.grouping h.board.R h.board.Z h.board.U h.board.W
  have pts := (List.nodup_append.mp (ordered.nodup_iff.mp a.exact.2.2.2.1)).1
  apply ParityInitBest.rearrange (nd.filter _) pts
  intro i
  rw [List.mem_filter,raw,decide_eq_true_eq,a.selectedReal]
  exact and_comm

theorem paid (a : h.Contact sc u) (busy : h.Busy u)
    (p : (h.walk.filter (raw u)).Perm L) (m : k∈h.ledger.cs) :
    (L.any (h.ledger.sets k))=true ↔ (h.ledger.link k).1 ∈ h.walk := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,mi,yes⟩
    have visit := (List.mem_filter.mp (p.mem_iff.mpr mi)).1
    exact (a.visited k m).2 i visit yes
  intro touched
  have nz := (a.visited.crosses a.phase.base.escrow.toNetwork m).mpr touched
  apply Classical.byContradiction
  intro none
  apply nz
  apply (ParityTight.zero _).mpr
  intro i mi yes
  obtain ⟨v,mv,g,inner⟩:=busy i mi
  exact none ⟨v,p.mem_iff.mp (List.mem_filter.mpr ⟨mv,decide_eq_true g⟩),inner k m yes⟩

theorem complete (a : h.Contact sc u) (busy : h.Busy u)
    (p : (h.walk.filter (raw u)).Perm L) : (expand h.ledger L).Perm h.walk := by
  have sel : hitCuts h.ledger L =
      h.ledger.cs.filter (fun k=>decide ((h.ledger.link k).1∈h.walk)) := by
    apply List.filter_congr
    intro k mk
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact paid a busy p mk
  obtain ⟨r,c,_⟩ := a.visited.subLists a.phase.base.escrow.toNetwork
  have rs : h.board.U=(hitCuts h.ledger L).map (fun k=>(h.ledger.link k).1) := by
    rw [sel]
    exact r
  have cs : h.board.W=(hitCuts h.ledger L).map (fun k=>(h.ledger.link k).2) := by
    rw [sel]
    exact c
  have sw := (ParityLayout.grouping h.board.R h.board.Z h.board.U h.board.W).symm
  have eq : (expand h.ledger L).Perm (h.board.R++h.board.Z++(h.board.U++h.board.W)) := by
    rw [rs,cs]
    exact (p.symm.trans (rearrange a)).append_right _
  exact (eq.trans sw).trans a.exact.2.2.1.symm

theorem recovered (a : h.Contact sc u) (busy : h.Busy u)
    (lib : Library u h.front h.ledger routes storage)
    (writable : h.diary=signedNotes h.front.desk h.front.mark
      (indexWords h.front h.ledger storage)) :
    (render sc u h).Perm h.walk ∧ (keys h).length≤h.walk.length ∧
      (reals sc u h).length≤h.walk.length ∧ (render sc u h).Nodup := by
  obtain ⟨r,k⟩:=request a lib writable
  have eq:=complete a busy r
  have lim : (reals sc u h).length≤h.walk.length := by
    rw [←r.length_eq]
    exact List.length_filter_le _ _
  exact ⟨eq,k,lim,eq.nodup_iff.mpr (a.exact.2.2.1.nodup_iff.mpr a.exact.2.2.2.1)⟩

#print axioms recovered
end PortEpoch.Physical.Sparse
