import PortChartGaugeLegacyPivot
import ParityShieldRound

/-! Specialize the two-direction support-transfer lemma to the copied, inverted and normalized arrays of an executable augmentation. -/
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

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

variable {f : Nat→Nat} {I : Nat→Nat→F}
    (ann : Annotated d G) (mk : k∈d.old)
    (side : ParityPeelPass.inside (d.gate k) i)
    (quiet : Cloaked d.M d.beforeRows d.beforeCols (d.gate k) i)
    (only : ParityNonzero.Only d.M d.X d.Y f)
    (sch : ParityInstall.Schedule d.X d.Y f (d.tags f) d.newGates)

include mk
omit [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] in
theorem gateIn : d.gate k∈d.oldGates := List.mem_map.mpr ⟨k,mk,rfl⟩

include ann
theorem missed {j : Nat} (m : j∈d.X++d.Y) : ¬ParityPeelPass.inside (d.gate k) j :=
  fun a=>(ParityTight.zero _).mp (ann.scan.missed _ mk) _ m
    (((ann.scan.ports _ (List.mem_append_left _ mk)).same _).mp a)

include side quiet only sch in
theorem installed :
    Cloaked (d.installed f) d.src (d.beforeCols++d.T) (d.gate k) i := by
  have slot := ann.plan.data.old _ (gateIn (d:=d) mk)
  have nd := ann.plan.labels
  have dis := (List.nodup_append.mp nd.before).1
  have old := ParityAugPrice.on_path ann.d ann.plan
  apply quiet.install side (ParityShieldRound.widen ann.d ann.plan sch)
    ((List.pairwise_append.mp ann.plan.data.order).2.2 _ (gateIn (d:=d) mk))
  intro q mq
  let x := (d.tags f).src q.row
  have mx : x∈d.X := sch.fromRow _ mq
  have my : f x∈d.Y := (only.1.row _ mx).1
  refine ⟨missed ann mk (List.mem_append_left _ mx),?_,old.2 my,
    missed ann mk (List.mem_append_right _ my),?_⟩
  · have n := (List.nodup_append.mp dis)
    change x≠(d.gate k).row
    rcases List.mem_append.mp mx with a|a
    · exact n.2.2 _ (nd.old.mem_iff.mpr (List.mem_append_right _ a)) _
        (List.mem_append_left _ slot.1)
    exact Ne.symm ((List.nodup_append.mp n.2.1).2.2 _ slot.1 _ a)
  have n := (List.nodup_append.mp nd.columns)
  change f x≠(d.gate k).col
  rcases List.mem_append.mp my with a|a
  · have pre := ann.labels.labels.nd
    have colN : (d.N++d.E).Nodup := by
      simp only [List.nodup_append,List.mem_append] at pre ⊢
      grind
    exact (List.nodup_append.mp colN).2.2 _ (nd.inside a) _ slot.2
  exact Ne.symm (n.2.2 _ slot.2 _ a)

include side quiet only sch in
theorem output
    (free : ParityRank.Free (d.installed f) (d.X++d.C) (d.Y++d.T))
    (prod : ∀ S, ParityInsertAug.Product d.src d.target S (d.installed f) I)
    (leg : legal (ParityPeelMixed.pad d.rows d.cols I)
      (ParityPeelMixed.program d.oldGates d.newGates)) :
    Silent d.table (d.gate k) i := by
  have l := ann.plan.labels
  have reg := ParityInsertAug.chart_free (ParityPeel.split_before l) (ParityPeel.split_after l)
    l.before (ParityPeel.outside l) free
  have data := ParityRestore.copied l ann.plan.data only sch
  have mem := gateIn (d:=d) mk
  have slot := data.old _ mem
  have sub : d.rows⊆d.target := fun _ m=>List.mem_append_left _ m
  have eq : ∀p∈d.oldGates,Secure (ParityPeelMixed.pad d.rows d.cols I) p := by
    intro p mp
    obtain ⟨a,b⟩:=data.old p mp
    exact ParityPeelMixed.secure_after (prod _) l.after reg sub
      (by simp only [Proposal.src,Proposal.beforeRows,List.mem_append];exact .inl (.inr (.inl a)))
      (List.mem_append_right _ (List.mem_append_left _ a))
      (l.sep _ (List.mem_append_right _ (List.mem_append_left _ b))) (data.separate _ b)
      (List.mem_append_right _ (List.mem_append_left _ b)) (data.active _ mp) (data.outside _ mp)
  have clip := (installed ann mk side quiet only sch).retain side (prod d.cols) l.after reg sub
    (fun _ m e=>ParityAugPrice.right_board ann.d ann.plan m e) ann.plan.post
    (sub (List.mem_append_right _ (List.mem_append_left _ slot.1)))
    (data.separate _ slot.2) (data.outside _ mem)
  rw [ann.table only prod]
  exact clip.repair side eq data.order leg mem

#print axioms installed
#print axioms output
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

