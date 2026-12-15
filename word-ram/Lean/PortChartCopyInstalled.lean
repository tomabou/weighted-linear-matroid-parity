import PortChartCopyThreshold
import PortChartContactRestart

/-! Unique support matching of the *installed* pivot.  This is
stronger than invertibility.  It enables a second deterministic
degree-one queue even with repeated aligned copy sources. -/
namespace PortChart.Copies
open Lean.Grind ParityNonzero ParityCopies ParityAcyclic
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M : Nat→Nat→F} {R C T : List Nat}
  {m f g : Nat→Nat} {i j k x y : Nat}

theorem enlarged (c : ParityCopies.Copies M R C T m) (one : Only M R C m)
    (nd : (rows c++(C++T)).Nodup) : ∃f,Only M (rows c) (C++T) f := by
  obtain ⟨b,d⟩:=labelled c nd
  obtain ⟨left,right,_⟩:=List.nodup_append.mp nd
  obtain ⟨sz,reg⟩:=ParityConcurrent.every c d.oldNd one T (fun _ e=>e) right (List.Perm.refl _)
  obtain ⟨f,pair⟩:=from_minor nd (ParityRank.free_minor _ _ _ left right sz reg)
  exact ⟨f,pair,fun _ other _ mi=>d.agree one other pair mi⟩

#print axioms enlarged
end PortChart.Copies

namespace PortChart.Exit
open Lean.Grind ParityCode ParityNonzero ParityPeelPass
  ForestLine.Executable PortChart.Copies

variable {F Q P : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : ParityBR.Graph Nat}

theorem Annotated.installedOnly (a : Annotated b G) :
    ∃ f, Only (b.installed b.matching) (b.X++b.C) (b.Y++b.T) f := by
  let c := ParityInstall.copies a.schedule a.only.1
  have old := ParityAugment.transfer (ParityInstall.same a.schedule b.M) a.only
  have choice : b.C=b.T.map c.row := by
    rw [Proposal.T,List.map_map]
    exact List.map_congr_left (fun p hp=>(a.schedule.key p hp).symm)
  have nd : ((b.X++b.C)++(b.Y++b.T)).Nodup := ParityAugment.disjoint a.plan.labels
  rw [choice] at nd ⊢
  exact enlarged c old nd

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {u : Input F P} {sc : Scalars P}

theorem Harvest.Contact.installedOnly (a : h.Contact sc u) :
    let b:=h.board
    ∃ f,Only (b.installed b.matching) (b.X++b.C) (b.Y++b.T) f :=
  a.annotation.installedOnly

#print axioms Annotated.installedOnly
#print axioms Harvest.Contact.installedOnly
end PortChart.Exit
