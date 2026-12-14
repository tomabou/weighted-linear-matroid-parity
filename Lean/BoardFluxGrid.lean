import BoardFluxMirror
import BoardFluxGoal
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



structure Grid (a : h.Contact sc u) (N : Nat→Nat→F) (v : Nat→Lex P) : Prop where
  row : ∀ k∈h.board.new,tip h.ledger k∈h.board.X→
    (grove a).Locked h.board.amount (amt h.board v) k (v (tip h.ledger k))
      (h.board.Y++h.board.T) (h.board.installed h.board.matching (tip h.ledger k)) N
  col : ∀ k∈h.board.new,tip h.ledger k∈h.board.Y→
    (grove a).Locked h.board.amount (amt h.board v) k (v (tip h.ledger k))
      (h.board.X++h.board.C) (fun i=>h.board.installed h.board.matching i (tip h.ledger k)) N

include a pkt
theorem imageGrid (zero : Zero (B) v) : Grid a (imageOf (B) v M) v := by
  constructor
  · intro k mk row y away eq
    refine reflectLine a pkt (oldBranch a pkt mk row) eq ?_
    by_cases col : y∈contraZone (B)
    · have hit := rawFront a pkt mk zero y (away.imp_left And.left) |>.1 row col
      refine Eq.trans (congr_lin _ ?_) hit
      intro j mj
      rw [mirrorAt (into pkt mj).1 col]
    apply zero_lin
    intro x mx
    have r := (into pkt mx).1
    have nz : reflected (B) M x y=0 := by
      rw [reflected,ite_eq_right (fun z=>col z.2),ite_eq_right (fun z=>oppositeBanks r z.2)]
    rw [nz];grind only
  intro k mk col y away eq
  refine reflectLine a pkt (oldStem a pkt mk col) eq ?_
  by_cases row : y∈(B).target
  · have hit := rawFront a pkt mk zero y (away.imp_left And.left) |>.2 col row
    refine Eq.trans (congr_lin _ ?_) hit
    intro j mj
    have ⟨m,n,_⟩:=fromSlot a.annotation pkt mj
    rw [reflection,mirrorAt row (List.mem_filter.mpr ⟨m,decide_eq_true n⟩)]
  apply zero_lin
  intro x mx
  have nx := (fromSlot a.annotation pkt mx).2.1
  have nz : reflected (B) M x y=0 := by
    rw [reflected,ite_eq_right (fun z=>nx z.1),ite_eq_right (fun z=>row z.1)]
  rw [nz];grind only

theorem Grid.retreat (q : Grid a N v) (sym : ∀x y,N x y=N y x)
    (fees : Tight (B).amount (amt (B) v) N) : Retreat h N v := by
  constructor
  · intro i mi j _ nz
    have eq := fees _ _ nz
    rw [(into pkt mi).2] at eq
    rw [eq];exact Std.le_refl _
  · intro i mi j _ nz
    rw [sym] at nz
    have eq := fees _ _ nz
    rw [(fromSlot a.annotation pkt mi).2.2] at eq
    rw [eq];exact Std.le_refl _
  · intro k mk t row y _ off ne eq
    exact q.row _ mk row _ (.inl ⟨off,ne⟩) eq
  intro k mk t col y _ off ne eq
  refine Eq.trans (congr_lin _ ?_) (q.col _ mk col _ (.inl ⟨off,ne⟩) eq)
  exact fun i _=>congrArg _ (sym y i)

theorem Grid.step (q : Grid a N v) (shell : (grove a).Shell N)
    (fees : Tight (B).amount (amt (B) v) N) (mk : k∈(B).new)
    (ir : (B).zones k r=true)
    (rate : Flow.Shape (B).amount (amt (B) v) ((B).zones k) (tip (W) k) r) :
    Grid a (Flow.turn (B).amount (amt (B) v) ((B).zones k) N (tip (W) k) r) v :=
  ⟨fun _ n row=>Garden.preserve shell mk ir rate fees (oldBranch a pkt n row) (q.row _ n row),
    fun _ n col=>Garden.preserve shell mk ir rate fees (oldStem a pkt n col) (q.col _ n col)⟩
end Boundary


#print axioms Boundary.Grid.step
end PortChart.Exit
