import PortChartGaugeRules

/-! Certified restart from the actual sweep output. This is a Station, not the more restrictive forward-only OpenPhase: a dormant top bud really is idle. -/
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

variable (busy : h.Busy u) (old : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (words : NewWords sc u h routes)

def post (h : Harvest F P) (routes : MapBook) :=
  (archive (reserve h.board) (selector h) (rack h.board) routes).tray

omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] [DecidableLE P] in
theorem postEq (h : Harvest F P) (routes : MapBook) :
    post h routes=sweep (reserve h.board) (selector h) (rack h.board) :=
  trayRead _ _ (initialLog (rack h.board) routes) _

include ok busy old words

theorem manifest :
    ∀k∈(reserve h.board).cs,Settled sc u (post h routes) (reserve h.board) (nextRoutes h routes) k := by
  rw [postEq]
  exact certify ok.vault durable (rule ok busy old words)

theorem reenter (base : OpenPhase sc u s w) (first : Roots sc u s) :
    let a := post h routes
    let f := stage u a (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)
    Station sc u f (reserve h.board) ∧ Free u f.desk f.mark ∧ Roots sc u f ∧ a.B=h.board.B' ∧
      Tour sc u (reserve h.board) (selector h) (rack h.board) a (reserve h.board).cs.reverse := by
  rw [postEq]
  exact reset ok.vault base.even (ok.residual base first) (rule ok busy old words)

omit ok busy old words [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] [DecidableEq P] in
theorem dormantBud (v : Vault sc u g w) (m : Top w k) (routes : MapBook) :
    role u g w routes (bud w k)=.idle := by
  have head := (headKey_iff v).mpr ⟨m,cabin_iff.mpr (.inr (rfl : bud w k=bud w k))⟩
  simp only [role,head,true_or,↓reduceIte]

#print axioms manifest
#print axioms reenter
#print axioms dormantBud
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

