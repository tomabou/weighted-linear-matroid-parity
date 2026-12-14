import PortChartGaugeLineage

/-! An untouched cut has exactly the same raw membership mask, bud, and tip before and after the actual augmentation. It cannot receive a fresh proxy from outside or lose an interior label. -/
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

omit [IntModule Q] [LE Q] [LT Q] in
theorem regroup (live : (d.B'++d.N').Perm (d.B++d.N)) :
    (rack d).axes.Perm (((d.B++d.N)++(d.D++d.E))++(d.T++d.C)) := by
  rw [List.append_assoc (d.B++d.N)]
  exact (rackAxes d).trans
    ((ParityPeel.swap d.B' d.dummyRows d.N' d.dummyCols).trans
      (live.append (ParityPeel.swap d.D d.T d.E d.C)))

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

omit [Field F] [DecidableEq F] [DecidableLE P] [LT P] [Std.LawfulOrderLT P]
    [Std.IsLinearOrder P] [OrderedAdd P] in
theorem decks (h : Harvest F P) :
    h.front.desk.shelf.rows.Perm h.board.beforeRows ∧
      h.front.desk.shelf.cols.Perm h.board.beforeCols :=
  ⟨(swapOrder h.front.desk.shelf.D h.walk).append_left _,
    (swapOrder h.front.desk.shelf.E h.walk).append_left _⟩

variable (mk : k∈h.board.old)
include ok mk

theorem label : k∈h.ledger.cs := ok.annotation.all.subset (List.mem_append_left _ mk)

omit [LT P] [Std.LawfulOrderLT P] in
theorem pinned :
    (h.board.gate k).row=(h.ledger.link k).1 ∧
      (h.board.gate k).col=(h.ledger.link k).2 :=
  ok.phase.base.escrow.toNetwork.unvisited mk

theorem fixed : (reserve h.board).link k=h.ledger.link k := by
  change ((h.board.active k).row,(h.board.active k).col)=_
  rw [show h.board.active k=h.board.gate k from ParityConnectSlots.retained ok.annotation.scan mk,
    (pinned ok mk).1,(pinned ok mk).2]

theorem insideOld (mi : h.ledger.sets k i=true) :
    ParityPeelPass.inside (h.board.gate k) i := by
  have src := ok.phase.base.escrow.toNetwork.loc.scope k (label ok mk) i mi
  apply ((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mpr
  exact (h.ledger.oldZone (a:=h.front.desk) src k).trans mi

theorem sharedSite (mi : h.ledger.sets k i=true) :
    i∈(rack h.board).axes ∧ i∉h.board.X++h.board.Y := by
  have nz := ok.phase.base.escrow.toNetwork.loc.scope k (label ok mk) i mi
  have no : i∉h.board.X++h.board.Y :=
    fun m=>missed ok.annotation mk m (insideOld ok mk mi)
  have old : i∈((h.board.B++h.board.N)++(h.board.D++h.board.E))++(h.board.U++h.board.W) :=
    (formerOrder _ h.walk).subset nz
  refine ⟨(regroup (d:=h.board) ok.annotation.plan.labels.live).mem_iff.mpr
    (List.mem_append_left _ ((List.mem_append.mp old).resolve_right ?_)),no⟩
  intro h₁
  rcases List.mem_append.mp h₁ with a|a
  · exact no (List.mem_append_left _ (List.mem_append_right _ a))
  exact no (List.mem_append_right _ (List.mem_append_right _ a))

theorem oldSite (mi : (reserve h.board).sets k i=true) : i∈h.front.desk.shelf.axes := by
  have ann := ok.annotation
  obtain ⟨live,yes⟩ := maskLive h.board mi
  have how := (regroup (d:=h.board) ann.plan.labels.live).subset live
  rcases List.mem_append.mp how with existing|fresh
  · exact (formerOrder _ h.walk).mem_iff.mpr (List.mem_append_left _ existing)
  have out := ParityConnect.exterior ann.labels mk
  rw [ann.S] at out
  exact False.elim (out i (List.perm_append_comm.subset fresh)
    (((ann.scan.ports _ (List.mem_append_left _ mk)).same _).mpr yes))

theorem sameMask : (reserve h.board).sets k=h.ledger.sets k := by
  funext i
  by_cases active : h.ledger.sets k i=true
  · exact (maskAxis h.board k (sharedSite ok mk active).1).trans
      (h.ledger.oldZone (a:=h.front.desk)
        (ok.phase.base.escrow.toNetwork.loc.scope _ (label ok mk) _ active) k)
  by_cases m : (reserve h.board).sets k i=true
  · exact (maskAxis h.board k (maskLive _ m).1).trans
      (h.ledger.oldZone (a:=h.front.desk) (oldSite ok mk m) k)
  exact (Bool.eq_false_iff.mpr m).trans (Bool.eq_false_iff.mpr active).symm

theorem sameBud : bud (reserve h.board) k=bud h.ledger k := by
  rw [bud,bud,sameMask ok mk,fixed ok mk]

#print axioms decks
#print axioms sharedSite
#print axioms oldSite
#print axioms sameMask
#print axioms sameBud
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

