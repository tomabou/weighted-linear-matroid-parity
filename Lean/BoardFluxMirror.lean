import BoardFluxGarden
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



def reflected (b : Proposal F (Lex P)) (M : Nat→Nat→F) (x y : Nat) :=
  if x∈b.target ∧ y∈contraZone b then M x y else
    if y∈b.target ∧ x∈contraZone b then M y x else 0

def imageOf (b : Proposal F (Lex P)) (v : Nat→Lex P) (M : Nat→Nat→F) :=
  Flow.close b.amount (amt b v) (reflected b M)

theorem oppositeBanks (r:x∈b.target) (c:x∈contraZone b) : False :=
  (of_decide_eq_true (List.mem_filter.mp c).2 : x∉b.target) r

theorem reflection (b : Proposal F (Lex P)) (M : Nat→Nat→F) (x y:Nat) :
    reflected b M x y=reflected b M y x := by
  rw [reflected,reflected]
  by_cases e : x∈b.target ∧ y∈contraZone b
  · rw [ite_eq_left e,ite_eq_right (fun q=>oppositeBanks q.1 e.2),ite_eq_left e]
  rw [ite_eq_right e,ite_eq_right e]

theorem mirrorAt (r:x∈b.target) (c:y∈contraZone b) : reflected b M x y=M x y :=
  ite_eq_left ⟨r,c⟩

theorem represented : reflected b M x y≠0 ↔ Raw b M x y := by
  constructor
  · unfold reflected
    split
    · next e =>
      exact fun ne=>.inr ⟨e.1,(List.mem_filter.mp e.2).1,
        of_decide_eq_true (List.mem_filter.mp e.2).2,ne⟩
    split
    · next e =>
      exact fun ne=>.inl ⟨e.1,(List.mem_filter.mp e.2).1,
        of_decide_eq_true (List.mem_filter.mp e.2).2,ne⟩
    exact fun n=>False.elim (n rfl)
  rintro (⟨r,m,n,h⟩|⟨r,m,n,h⟩)
  · rw [reflection,mirrorAt r (List.mem_filter.mpr ⟨m,decide_eq_true n⟩)]
    exact h
  rw [mirrorAt r (List.mem_filter.mpr ⟨m,decide_eq_true n⟩)]
  exact h

theorem imageSym (b : Proposal F (Lex P)) (v : Nat→Lex P) (M : Nat→Nat→F) (x y:Nat) :
    imageOf b v M x y=imageOf b v M y x := by
  unfold imageOf Flow.close
  rw [reflectSep b x y,AddCommMonoid.add_comm (amt b v x) _,reflection]

theorem imageSpec : imageOf b v M x y≠0 ↔
    b.amount x y=amt b v x+amt b v y ∧ Raw b M x y := by
  constructor
  · intro nz
    have e:=Flow.closeHigh _ _ _ nz
    exact ⟨e.1,represented.mp e.2⟩
  rintro ⟨tie,hit⟩
  rw [imageOf,Flow.close,ite_eq_left tie]
  exact represented.mpr hit

theorem rawBound {b : Proposal F (Lex P)} (pkt : Packet b M v) (hit : Raw b M x y) :
    b.amount x y≤amt b v x+amt b v y := by
  rcases hit with ⟨r,m,n,h⟩|⟨r,m,n,h⟩
  · unfold amt PortChart.Boundary.moved
    rw [reflectSep b x y,AddCommMonoid.add_comm]
    simp only [col,ite_eq_left r,ite_eq_right n]
    exact pkt.raw _ r _ m n h
  unfold amt PortChart.Boundary.moved
  simp only [col,ite_eq_left r,ite_eq_right n]
  exact pkt.raw _ r _ m n h

include a pkt
theorem reflectLine {xs : List Nat} {α : Nat→F} {z : Lex P}
    (line : (grove a).Line (B).amount (amt (B) v) k z xs α)
    (eq : (B).amount (T₀) y=z+amt (B) v y)
    (old : Orthogonal xs α (reflected (B) M) y) :
    Orthogonal xs α (imageOf (B) v M) y := by
  refine Eq.trans (congr_lin _ ?_) old
  intro i mi
  by_cases tie : (B).amount i y=amt (B) v i+amt (B) v y
  · rw [imageOf,Flow.close,ite_eq_left tie]
  by_cases off : α i=0
  · rw [off]
    grind only
  have empty : reflected (B) M i y=0 := by
    apply Classical.byContradiction
    intro nz
    have bound := rawBound pkt (represented.mp nz)
    have dis : (B).amount (T₀) y ≤ (B).amount (T₀) i+(B).amount i y :=
      ForestLine.CutShear.triangle (S:=(B).zones)
        (q:=(B).p) (cs:=(B).cs) (fun j mj=>(a.paid j mj).1) _ _ _
    have top : (B).amount (T₀) i≤z-amt (B) v i := line.ridge.pay i mi off
    grind only
  rw [imageOf,Flow.close,ite_eq_right tie,empty]
end Boundary


#print axioms Boundary.reflectLine
end PortChart.Exit
