import PortChartGaugeGenerated

/-! The generated list contains every externally incident interior port after its same-slot rank-one gauge. Earlier child lists remain valid. -/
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

variable (v : Vault sc u g w) (p₁ : Pivot g w k r) (children : ∀j,Child w j k→Settled sc u g w routes j)
include v p₁

theorem Child.proper (c : Child w j k) : ¬Below w.sets k j := by
  intro kj
  exact c.ne (Order.antisymmetric v.top.order (List.mem_reverse.mpr c.key)
    (List.mem_reverse.mpr p₁.key) c.below kj)

variable [Std.IsLinearOrder P] [OrderedAdd P]
include children

theorem childStable (c : Child w j k) : Settled sc u (clear g w k r) w routes j :=
  (keeps v p₁ c.key (c.proper v p₁)).settled (children _ c)

theorem covered (pick : ∀i,i∈routes k ↔ Eligible g w routes k r i)
    (i : Nat) (active : w.sets k i=true) (ex : exposed (clear g w k r) w k i) :
    i∈routes k := by
  obtain ⟨x,outsideK,hit⟩ := ex
  obtain ⟨_,effect,erased,_⟩ := done v p₁
  have off : cabin w k x≠true := fun e=>Bool.false_ne_true (outsideK.symm.trans e)
  have away : w.sets k x=false := Bool.eq_false_iff.mpr
    (fun e=>off (cabin_iff.mpr (.inl e)))
  refine (pick _).mpr ⟨v.scope _ p₁.key _ active,active,?_,?_,?_⟩
  · intro e
    subst i
    exact off (cabin_iff.mpr (arrive effect.vault p₁.key hit))
  · intro e
    subst i
    exact erased x away (Gauge.swap hit)
  intro j c atJ
  refine (childStable v p₁ children c).2 i atJ ⟨x,?_,hit⟩
  apply Bool.eq_false_iff.mpr
  intro member
  exact Bool.false_ne_true (away.symm.trans
    (Reopen.inside v c.key p₁.key c.ne c.below member))

#print axioms childStable
#print axioms covered
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

