import PortEpochInspect
import PortChartWalkCut
/-! Semantics of the two-stage union selector. Unlike a global list of
archived routes, neither its input nor its output layout depends on the
length or number of any historical pages. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortChart.Exit (Library signedNotes indexWords)
variable {h : Harvest F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

def output (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  let L:=hot sc u h
  L++bundle h.ledger L h.ledger.cs.reverse

theorem pairs (w : Books P) (L ks : List Nat) :
    bundle w L ks=ends ((ks.filter (fun k=>L.any (w.sets k))).map w.link) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change note w L k++bundle w L ks=_
    rw [ih,note,List.filter_cons]
    split <;> rfl

theorem union (w : Books P) (L : List Nat) : (L++bundle w L w.cs.reverse).Perm (expand w L) := by
  rw [pairs,List.filter_reverse,expand]
  apply List.Perm.append_left
  have d:=ParityLayout.ends_perm
    ((List.reverse_perm (hitCuts w L)).map w.link)
  apply d.trans
  have v:=(ParityLayout.split_dummy ((hitCuts w L).map w.link)).symm
  simpa only [ParityLayout.dr,ParityLayout.dc,List.map_map,Function.comp_def] using v

structure Outline (sc : Scalars P) (u : Input F P) (h : Harvest F P) (N : Nat) : Prop where
  order : (output sc u h).Perm h.walk
  limit : (hot sc u h).length + (bundle h.ledger (hot sc u h) h.ledger.cs.reverse).length≤N
  support : ∀i∈hot sc u h,i<N

theorem derive (a : h.Contact sc u) (busy : h.Busy u)
    (lib : Library u h.front h.ledger routes storage)
    (writable : h.diary=signedNotes h.front.desk h.front.mark
      (indexWords h.front h.ledger storage)) (bound : ∀i∈h.front.desk.shelf.axes,i<N) :
    Outline sc u h N := by
  have sub : h.walk⊆h.front.desk.shelf.axes := by
    have cut := a.phase.base.escrow.transaction a.phase.base.armed.ready.live a.cards.openEdges
      a.cards.ports a.collision a.distinct
    intro i m
    rcases List.mem_append.mp (cut.listed.subset m) with l|r
    · exact List.mem_append_left _ (h.front.desk.shelf.rowSub h.walk l)
    exact List.mem_append_right _ (h.front.desk.shelf.colSub h.walk r)
  have ok : h.walk⊆List.range N:=fun _ m=>List.mem_range.mpr (bound _ (sub m))
  have nd:=a.exact.2.2.1.nodup_iff.mpr a.exact.2.2.2.1
  have order : (output sc u h).Perm h.walk :=
    (union h.ledger (hot sc u h)).trans
      (complete a busy ((request a lib writable).1.trans (hot_ok a).symm))
  refine ⟨order,?_,fun i m=>bound _ (sub (order.subset (List.mem_append_left _ m)))⟩
  rw [←List.length_append]
  change (output sc u h).length≤N
  rw [order.length_eq]
  simpa only [List.length_range] using ParityDefect.subset_bound nd ok

#print axioms derive

end PortEpoch.Physical.Reader

