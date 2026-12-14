import BoardFluxShell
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



variable (ok : Vault sc u g w) (pv : Pivot g w k r)
local notation "T" => tip w k
local notation "C" => cross g.M

theorem crossGet (g : Tray F) (w : Books P) (k x y : Nat) :
    cross g.M x y=get g w k x y+get g w k y x := by
  unfold Reopen.Gauge.get
  split
  · rfl
  exact AddCommMonoid.add_comm _ _

include ok pv
theorem tipGet (i : Nat) : get g w k (T) i=(C) i (T) := by
  have nz:=pivotNonzero ok pv
  unfold Reopen.Gauge.get at *
  rw [cross_swap]
  split at nz
  · next e=> rw [ite_eq_left e,cross_row ok.grounded.sparse (ok.grounded.sparse.2 _ _ nz).1]
  next e =>
    rw [ite_eq_right e,cross_swap,cross_col ok.grounded.sparse (ok.grounded.sparse.2 _ _ nz).2]

theorem donorGet (i : Nat) : get g w k i r=(C) r i := by
  have nz:=pivotNonzero ok pv
  unfold Reopen.Gauge.get at *
  split at nz
  · next e=> rw [ite_eq_left e,cross_swap,cross_col ok.grounded.sparse (ok.grounded.sparse.2 _ _ nz).2]
  next e =>
    rw [ite_eq_right e,cross_row ok.grounded.sparse (ok.grounded.sparse.2 _ _ nz).1]

theorem clearAngle (mx : x∈g.axes) (y : Nat) :
    get (clear g w k r) w k x y =
      get g w k x y-angle (w.sets k) (C) (T) r y x := by
  rw [chart ok pv.key,angle,tipGet ok pv,tipGet ok pv,donorGet ok pv]
  cases e:w.sets k x
  · rw [ite_eq_left (show x∈support w k g.axes from List.mem_filter.mpr ⟨mx,by rw [e];rfl⟩),ite_eq_right (by decide : false≠true)]
    simp only [Field.div_eq_mul_inv];grind only
  have no : x∉support w k g.axes := by
    intro f
    have z := (List.mem_filter.mp f).2
    rw [e] at z
    contradiction
  rw [ite_eq_right no,ite_eq_left rfl];grind only

theorem clearTurn (mx : x∈g.axes) (my : y∈g.axes) :
    cross (clear g w k r).M x y=Flow.tilt (w.sets k) (C) (T) r x y := by
  rw [crossGet _ w k,clearAngle ok pv mx,clearAngle ok pv my,Flow.tilt,crossGet g w k x y]
  grind only
end Boundary


#print axioms Boundary.clearTurn
end PortChart.Exit
