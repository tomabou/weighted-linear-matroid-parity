import PortChartGaugeRules

/-! Real masks and immediate containment transport unchanged through the fresh-pair relabeling, even for touched keys. -/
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

include ok

theorem lines (_mk : k∈h.board.cs) (mi : i∈ends (graph u)) :
    (reserve h.board).sets k i=h.ledger.sets k i :=
  (maskAxis h.board k (axisReal ok.vault mi)).trans (ok.realZone mi)

theorem parent (mj : j∈h.board.cs) (mk : k∈h.board.cs) :
    Below (reserve h.board).sets j k ↔ Below h.ledger.sets j k := by
  constructor
  · intro sub i m
    have hit := ok.annotation.below (ok.annotation.rosterOrder.mem_iff.mpr mj)
      (ok.annotation.rosterOrder.mem_iff.mpr mk) sub
    have src := ok.phase.base.escrow.toNetwork.loc.scope j mj i m
    have atJ : h.board.zones j i=true :=
      (h.ledger.oldZone (a:=h.front.desk) src j).trans m
    exact (h.ledger.oldZone (a:=h.front.desk) src k).symm.trans (hit _ atJ)
  intro sub
  exact maskChild (b:=h.board) (fun i m=>sub (h.ledger.copied h.front.desk.vacant i) m)

theorem children (mk : k∈h.board.cs) :
    Child (reserve h.board) j k ↔ Child h.ledger j k := by
  have perm := ok.annotation.rosterOrder
  constructor
  · intro c
    have mj := perm.subset c.key
    refine ⟨mj,c.ne,(parent ok mj mk).mp c.below,?_⟩
    intro l ml jl lk
    exact c.direct _ (perm.mem_iff.mpr ml) ((parent ok mj ml).mpr jl)
      ((parent ok ml mk).mpr lk)
  intro c
  refine ⟨perm.mem_iff.mpr c.key,c.ne,(parent ok c.key mk).mpr c.below,?_⟩
  intro l ml jl lk
  have old := perm.subset ml
  exact c.direct _ old ((parent ok c.key old).mp jl) ((parent ok old mk).mp lk)

#print axioms lines
#print axioms parent
#print axioms children
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

