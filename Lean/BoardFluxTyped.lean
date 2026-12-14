import BoardFluxQuiet
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)

variable {xs ys : List Nat} {α β : Nat→F} {ξ η : Lex P} {n f : Nat}


def Banks (b : Proposal F (Lex P)) (x y:Nat) :=
  (x∈b.target ∧ y∈contraZone b) ∨ (y∈b.target ∧ x∈contraZone b)

def Colored (b : Proposal F (Lex P)) (N : Nat→Nat→F) :=
  ∀x y, N x y≠0→Banks b x y

theorem Banks.flip (r:Banks b x y) : Banks b y x := r.elim Or.inr Or.inl

theorem Banks.join (xt : Banks b x i) (tr : Banks b i r) (ry : Banks b r y) :
    Banks b x y := by
  rcases xt with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases tr with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact False.elim (oppositeBanks h₃ h₂)
  · rcases ry with ⟨_,v⟩|⟨_,v⟩
    · exact .inl ⟨h₁,v⟩
    exact False.elim (oppositeBanks h₃ v)
  · rcases ry with ⟨v,_⟩|⟨v,_⟩
    · exact False.elim (oppositeBanks v h₄)
    exact .inr ⟨v,h₂⟩
  exact False.elim (oppositeBanks h₁ h₄)

theorem Colored.usable (col : Colored b N) (sym : ∀i j,N i j=N j i)
    (nz:N x y≠0) : Raw b N x y := by
  rcases col x y nz with ⟨row,other⟩|⟨row,other⟩
  · exact .inr ⟨row,(List.mem_filter.mp other).1,of_decide_eq_true (List.mem_filter.mp other).2,nz⟩
  exact .inl ⟨row,(List.mem_filter.mp other).1,of_decide_eq_true (List.mem_filter.mp other).2,
    by rw [sym]; exact nz⟩

theorem imageColor : Colored b (imageOf b v M) := by
  intro x y nz
  rcases (imageSpec.mp nz).2 with ⟨r,c,o,_⟩|⟨r,c,o,_⟩
  · exact .inr ⟨r,List.mem_filter.mpr ⟨c,decide_eq_true o⟩⟩
  exact .inl ⟨r,List.mem_filter.mpr ⟨c,decide_eq_true o⟩⟩

include a pkt
theorem nextColor (rep : Replay a M v g N) (col : Colored (B) N)
    (ml:l∈(B).new) (pv:Pivot g (W) l r) :
    Colored (B) (Flow.turn (B).amount (amt (B) v) ((B).zones l) N (tip (W) l) r) := by
  have pivot : N (tip (W) l) r≠0 := by
    rw [rep.agree (currentTip a ml) (receiverAxis a ml pv) (rate a pkt ml pv).pivot]
    exact (cross_touch rep.vault.grounded.sparse _ _).mpr pv.hit
  have chain {x y} (s : angle ((B).zones l) N (tip (W) l) r x y≠0) : Banks (B) x y :=
    (col _ _ (arcHit s).1).join (col _ _ pivot) (col _ _ (arcHit s).2.1)
  intro x y nz
  by_cases p₁ : N x y≠0
  · exact col _ _ p₁
  by_cases p₂ : angle ((B).zones l) N (tip (W) l) r x y≠0
  · exact chain p₂
  by_cases p₃ : angle ((B).zones l) N (tip (W) l) r y x≠0
  · exact (chain p₃).flip
  exact False.elim (nz (by unfold Flow.turn Flow.close Flow.tilt;split <;>grind only))

end Boundary


#print axioms Boundary.nextColor
end PortChart.Exit
