import PortChartGaugeAbsorb
import ParityShieldDet

/-! The restricted inverse minor contains exactly the selected real endpoints plus every active dummy pair. Its complementary old-coordinate chart exchanges only old dummy pairs, so it is independent. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y : List Nat}

def rows (d : Proposal F Q) := d.Z++d.dummyRows
def cols (d : Proposal F Q) := d.R++d.dummyCols
def sites (d : Proposal F Q) := rows d++cols d

variable (h : Annotated d G)
include h

theorem part : rows d⊆d.rows ∧ cols d⊆d.cols := by
  have l := h.plan.labels
  constructor
  · intro i m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp
      (fun a=>l.new.mem_iff.mpr (List.mem_append_right _ a)) id)
  intro i m
  rcases List.mem_append.mp m with a|a
  · have mb := l.old.mem_iff.mpr (List.mem_append_right _ a)
    have mn := l.live.mem_iff.mpr (List.mem_append_left _ mb)
    apply List.mem_append_left
    apply (List.mem_append.mp mn).resolve_left
    intro bad
    rcases List.mem_append.mp (l.new.mem_iff.mp bad) with hz|hz
    · have nd := l.old.nodup_iff.mp (List.nodup_append.mp (List.nodup_append.mp l.before).1).1
      exact (List.nodup_append.mp nd).2.2 _ hz _ a rfl
    exact l.sep _ (List.mem_append_left _ (l.inside hz))
      (List.mem_append_left _ (List.mem_append_left _ mb))
  exact List.mem_append_right _ a


theorem distinct : (sites d).Nodup := by
  have q := List.nodup_append.mp h.postNd
  have rel := List.nodup_append.mp (ParityAugment.basic h.plan.labels)
  have u₁ : d.Z.Nodup := (List.nodup_append.mp rel.2.1).1
  have u₂ : d.R.Nodup := (List.nodup_append.mp rel.1).1
  have u₃ := List.nodup_append.mp q.1
  have u₄ := List.nodup_append.mp q.2.1
  have s := part h
  refine List.nodup_append.mpr ⟨?_,?_,fun _ i _ j=>q.2.2 _ (s.1 i) _ (s.2 j)⟩
  · refine List.nodup_append.mpr ⟨u₁,u₃.2.1,fun i hi j hj=>u₃.2.2 _ ?_ _ hj⟩
    exact h.plan.labels.new.mem_iff.mpr (List.mem_append_right _ hi)
  refine List.nodup_append.mpr ⟨u₂,u₄.2.1,?_⟩
  intro i hi j hj
  have l := h.plan.labels
  have mb := l.old.mem_iff.mpr (List.mem_append_right _ hi)
  have mn := l.live.mem_iff.mpr (List.mem_append_left _ mb)
  rcases List.mem_append.mp mn with ma|ma
  · exact q.2.2 _ (List.mem_append_left _ ma) _ (List.mem_append_right _ hj)
  exact u₄.2.2 _ ma _ hj

theorem shape :
    d.src.Perm (((d.H++d.R)++d.C)++(d.D++d.U)) ∧
    d.target.Perm ((d.H++d.W)++rows d) := by
  constructor
  · apply List.Perm.trans ((h.plan.labels.old.append_right _).append_right _)
    exact ParityPeel.spin _ _ _
  apply List.Perm.trans ((h.plan.labels.new.append_right _).append_right _)
  rw [List.append_assoc d.H]
  exact ParityPeel.spin _ _ _

theorem balanced : (rows d).length=(cols d).length ∧
    (d.D++d.U).length=(d.E++d.W).length := by
  have eq := (ParityNonzero.regular (ParityAugment.basic h.plan.labels) h.only).1
  have pw := h.plan.labels.paired
  have sz := h.fits.2.2
  simp only [rows,cols,Proposal.dummyRows,Proposal.dummyCols,Proposal.T,Proposal.C,
    List.length_append,List.length_map] at eq sz ⊢
  omega


omit h [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] in
theorem variant :
    ((d.H++d.W)++cols d).Perm (((d.H++d.R)++d.C)++(d.E++d.W)) := by
  apply List.Perm.trans (ParityPeel.swap _ _ d.R d.dummyCols)
  rw [Proposal.dummyCols,←List.append_assoc d.W,List.append_assoc (d.H++d.R)]
  apply List.Perm.append_left
  exact (List.perm_append_comm.trans (List.perm_append_comm.append_left _))

theorem alternate (base : ParityRank.Free d.M (d.D++d.U) (d.E++d.W)) :
    Basis (ParityInsertAug.column d.src (d.installed d.matching)) d.src
      ((d.H++d.W)++cols d) := by
  have s := h.plan.labels
  have outside : ∀ i∈d.E++d.W,i∉d.src := fun i m=>s.sep _ (List.mem_append_right _ m)
  have sub : (d.H++d.R)++d.C ⊆ d.src := by
    intro x m
    exact (shape h).1.mem_iff.mpr (List.mem_append_left _ m)
  apply ParityPeel.chart_basis (shape h).1 (variant (d:=d)) s.before _ (balanced h).2 outside
  · apply ParityShieldDet.restrict base
    intro i mi j mj
    exact ParityInstall.keep _ _ _ _ _
      (fun _ hp=>ParityRestore.new_label s (List.mem_append_right _ mi) hp)
      (fun p hp e=>h.plan.fresh _ hp (e ▸ List.mem_append_right _ mj))
  apply (variant (d:=d)).nodup_iff.mpr
  exact List.nodup_append.mpr
    ⟨(List.nodup_append.mp ((shape h).1.nodup_iff.mp s.before)).1,
      s.columns,fun i mi j mj e=>outside _ mj (e ▸ sub mi)⟩

theorem pivot (cap : Capital A rs d)
    (base : ParityRank.Free d.M (d.D++d.U) (d.E++d.W)) :
    ParityRank.Free d.pivot (rows d) (cols d) := by
  exact ParityPeel.complement (cap.pivot (cols d)) (shape h).2
    (fun _ m=>m) (alternate h base)

#print axioms distinct
#print axioms shape
#print axioms balanced
#print axioms pivot
end Spine
end Gauge
end Reopen
end Exit
end PortChart

