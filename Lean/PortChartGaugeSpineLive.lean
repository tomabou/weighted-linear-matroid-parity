import PortChartGaugeSpineForce
import PortChartVisitedPay

/-! Instantiation on the executable Harvest. No cut orientation restriction or assumption that the crossing endpoint is real occurs in the contact theorem. -/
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
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

omit [Field F] [DecidableEq F] in
theorem popEq {p q : Nat→Bool} (eq : ∀i∈X,p i=q i) : pop p X=pop q X := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [pop,pop,eq i List.mem_cons_self,ih (fun _ m=>eq _ (List.mem_cons_of_mem _ m))]

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)
include ok

theorem labels :
    (sites h.board).Perm ((h.board.R++h.board.Z)++ends (reserve h.board).ds) := by
  let d := h.board
  have l := ok.vault.layout
  have row : d.dummyRows.reverse=dr (reserve d).ds := l.1
  have col : d.dummyCols.reverse=dc (reserve d).ds := l.2
  refine (ParityPeel.swap d.Z d.dummyRows d.R d.dummyCols).trans
    (List.perm_append_comm.append (List.Perm.trans ?_ (split_dummy _)))
  rw [←row,←col]
  exact (List.reverse_perm _).symm.append (List.reverse_perm _).symm

theorem onShelf : sites h.board⊆(rack h.board).axes := by
  intro i m
  apply (rackAxes _).mem_iff.mpr
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun mi=>(part ok.annotation).1 mi)
    (fun mi=>(part ok.annotation).2 mi))

theorem realAxis : h.board.R++h.board.Z⊆(rack h.board).axes := by
  intro i m
  exact onShelf ok ((labels ok).mem_iff.mpr (List.mem_append_left _ m))

theorem realized : Panel (rack h.board) (reserve h.board) (rows h.board) (cols h.board)
    (h.board.R++h.board.Z) := by
  let d := h.board
  have c := ok.annotation
  refine ⟨labels ok,distinct c,(balanced c).1,?_,?_,table c ok.capital ok.dummyFree,?_,?_⟩
  · intro i m
    exact List.mem_append_right _ (List.mem_reverse.mp m)
  · intro i m
    exact List.mem_append_right _ (List.mem_reverse.mp m)
  · exact ok.visitedPay.trans (price_perm _ c.rosterOrder).symm
  intro k m
  exact (congrArg (·%2) (popEq (p:=mask d k) (q:=d.zones k) (X:=sites d)
    (fun _ mi=>maskAxis d k (onShelf ok mi)))).trans
      (ok.visitedOdd (c.rosterOrder.subset m))

theorem reachedContact {pick : Pick F} {ks : List Nat}
    (at₀ : Reached (reserve h.board) pick (rack h.board) g ks)
    (mk : k∈h.board.new)
    (nz : price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k))≠0) :
    ∃ r,Pivot g (reserve h.board) k r := by
  have panel := (realized ok).reach ok.vault at₀
  have m : k∈(reserve h.board).cs :=
    List.mem_reverse.mpr (List.mem_append_right _ mk)
  obtain ⟨before,_,rfl⟩ := at₀
  have next := (tour ok.vault pick before).vault
  apply panel.contact next m
  change price h.board.signed ((h.board.R++h.board.Z).filter (mask h.board k))≠0
  have e := List.filter_congr (p:=mask h.board k) (q:=h.board.zones k)
    (l:=h.board.R++h.board.Z) (fun _ mi=>maskAxis h.board k (realAxis ok mi))
  rwa [e]

#print axioms realized
#print axioms reachedContact
end Spine
end Gauge
end Reopen
end Exit
end PortChart

