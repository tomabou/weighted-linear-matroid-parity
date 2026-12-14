import PortChartGaugeHeritage

/-! Any actual exterior incidence of a retained cut was already exposed on entry. No prior full-zero condition toward the bud is required. -/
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
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

variable (mk : k∈h.board.old)
include ok mk

theorem outside (mj : j∈h.front.desk.shelf.axes)
    (out : ¬ParityPeelPass.inside (h.board.gate k) j) :
    h.ledger.sets k j=false := by
  apply Bool.eq_false_iff.mpr
  intro active
  exact out (((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mpr
    ((h.ledger.oldZone (a:=h.front.desk) mj k).trans active))

theorem cloak (silent : ¬exposed h.front.desk.shelf h.ledger k i) :
    Cloaked h.board.M h.board.beforeRows h.board.beforeCols (h.board.gate k) i := by
  have old := ok.phase.base.armed.ready.live.sparse
  have gate := old.2 _ _ (ok.cards.secure _ (label ok mk)).1
  have hold := pinned ok mk
  have stay (j : Nat) (mj : j∈h.front.desk.shelf.axes)
      (no : ¬ParityPeelPass.inside (h.board.gate k) j)
      (hit : Touch h.front.desk.shelf.M i j) : j=bud h.ledger k := by
    apply Classical.byContradiction
    intro ne
    apply silent
    exact ⟨j,by simp only [cabin,outside ok mk mj no,decide_eq_false ne,Bool.false_or],hit⟩
  constructor
  · intro _ j mj no diff
    have col := (decks h).2.mem_iff.mpr mj
    apply Classical.byContradiction
    intro hit
    have e := stay j (List.mem_append_right _ col) no (.inl hit)
    rw [bud] at e
    split at e
    · exact diff (e.trans hold.2.symm)
    exact Shelf.noCross old gate.1 (e ▸ col)
  intro _ j mj no diff
  have row := (decks h).1.mem_iff.mpr mj
  apply Classical.byContradiction
  intro hit
  have e := stay j (List.mem_append_left _ row) no (.inr hit)
  rw [bud] at e
  split at e
  · exact Shelf.noCross old (e ▸ row) gate.2
  exact diff (e.trans hold.1.symm)

theorem survived (mi : h.ledger.sets k i=true)
    (silent : ¬exposed h.front.desk.shelf h.ledger k i) :
    Silent h.board.table (h.board.gate k) i := by
  obtain ⟨_,f,_,only,sch,free,I,_,_,prod,_,_,_,leg,_⟩ := ok.after
  exact output ok.annotation mk (insideOld ok mk mi) (cloak ok mk silent)
    only sch free prod leg

theorem exposedBefore (mi : (reserve h.board).sets k i=true)
    (hit : exposed (rack h.board) (reserve h.board) k i) :
    exposed h.front.desk.shelf h.ledger k i := by
  have old : h.ledger.sets k i=true := (sameMask ok mk).symm ▸ mi
  apply Classical.byContradiction
  intro silent
  have hold := survived ok mk old silent
  obtain ⟨j,off,actual⟩ := hit
  have no : ¬ParityPeelPass.inside (h.board.gate k) j := by
    intro yes
    have z := ((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mp yes
    have live := (Shelf.places ok.vault.grounded.sparse actual).2
    have on : (reserve h.board).sets k j=true := (maskAxis _ _ live).trans z
    rw [cabin,on] at off
    contradiction
  have diff : j≠bud h.ledger k := by
    intro e
    have jt : cabin (reserve h.board) k j=true :=
      cabin_iff.mpr (.inr (e.trans (sameBud ok mk).symm))
    exact Bool.false_ne_true (off.symm.trans jt)
  have eq := pinned ok mk
  have miss : h.ledger.sets k j=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact no (insideOld ok mk e)
  have separate := (ok.phase.base.escrow.toNetwork.own _ (label ok mk) _ (label ok mk)).mpr rfl
  have far : j≠(h.ledger.link k).1 ∧ j≠(h.ledger.link k).2 := by
    unfold bud at diff
    cases a : h.ledger.sets k (h.ledger.link k).1 <;>
      cases b : h.ledger.sets k (h.ledger.link k).2 <;> grind only
  rcases actual with e|e
  · exact e (hold.1 _ no (fun a=>far.2 (a.trans eq.2)))
  exact e (hold.2 _ no (fun a=>far.1 (a.trans eq.1)))

#print axioms cloak
#print axioms survived
#print axioms exposedBefore
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

