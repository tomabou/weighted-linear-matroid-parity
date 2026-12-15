import PortChartGaugeSpine

/-! All cropped cells and both actual post-pivot normalization passes preserve the selected minor. These are the executable Proposal arrays, not a surrogate pivot. -/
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

variable {ps : List (Gate Nat)}

omit [DecidableEq F] in
theorem passes (free : ParityRank.Free M X Y) (nd : Y.Nodup)
    (within : ∀p∈ps,p.row∈X ∧ p.col∈Y) :
    ParityRank.Free (ParityPeelPass.run M ps) X Y := by
  induction ps generalizing M with
  | nil => exact free
  | cons p ps ih =>
    obtain ⟨a,b⟩ := within _ List.mem_cons_self
    exact ih (ParityShieldDet.contains (p:=p) free nd (.inl a) (.inl b))
      (fun _ m=>within _ (List.mem_cons_of_mem _ m))

variable (h : Annotated d G)
include h

theorem gates :
    ∀ p∈ParityPeelMixed.program d.oldGates d.newGates,p.row∈rows d ∧ p.col∈cols d := by
  intro p mp
  have mem : p ∈ d.oldGates++d.newGates := by
    rcases List.mem_append.mp mp with a|a
    · exact List.mem_append_right _ a
    exact List.mem_reverse.mp a
  apply And.intro (List.mem_append_right _ _) (List.mem_append_right _ _)
  · rcases List.mem_append.mp mem with a|a
    · exact List.mem_append_left _ (h.plan.data.old p a).1
    exact List.mem_append_right _ (h.plan.data.new p a).1
  rcases List.mem_append.mp mem with a|a
  · exact List.mem_append_left _ (h.plan.data.old p a).2
  exact List.mem_append_right _ (h.plan.data.new p a).2

theorem table (cap : Capital A rs d)
    (base : ParityRank.Free d.M (d.D++d.U) (d.E++d.W)) :
    ParityRank.Free d.table (rows d) (cols d) := by
  rw [h.table h.only cap.pivot]
  apply passes _ (List.nodup_append.mp (distinct h)).2.1 (gates h)
  apply ParityShieldDet.restrict (pivot h cap base)
  intro i m j n
  have z := part h
  exact ite_eq_left ⟨z.1 m,z.2 n⟩

theorem chartMinor (cap : Capital A rs d)
    (base : ParityRank.Free d.M (d.D++d.U) (d.E++d.W)) :
    ParityOptimal.minor (rack d).M (rows d) (cols d)≠0 := by
  obtain ⟨l,r,_⟩ := List.nodup_append.mp (distinct h)
  exact ParityRank.free_minor _ _ _ l r (balanced h).1 (table h cap base)

#print axioms passes
#print axioms table
#print axioms chartMinor
end Spine
end Gauge
end Reopen
end Exit
end PortChart

