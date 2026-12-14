import BoardFluxFrame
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



include a pkt zero mk busy p
theorem frontZero (off : (B).zones k y=false) (ne : y≠bud (W) k) :
    imageOf (B) v M (tip (W) k) y=0 := by
  have gone:=vanishEvery a pkt zero busy p mk
  have notin : (B).zones k (bud (W) k)=false := (grove a).outer k mk
  have twin : tip (W) k=((B).active k).row ∧ bud (W) k=((B).active k).col ∨
      tip (W) k=((B).active k).col ∧ bud (W) k=((B).active k).row := by
    unfold tip bud
    split
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  apply Classical.byContradiction
  intro live
  obtain ⟨tie,raw⟩:=imageSpec.mp live
  rcases twin with ⟨lt,lb⟩|⟨lt,lb⟩
  · have ix : tip (W) k∈(B).target := by
      rw [lt]
      exact (into pkt (List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩))).1
    have test : useC ((B).active k) y := by
      rw [lb] at notin ne
      exact ⟨(covers a.annotation mk y).1.mp (decide_eq_true (notin.trans off.symm)),ne⟩
    rcases raw with ⟨_,_,no,_⟩|⟨_,hy,no,nz⟩
    · exact no ix
    rw [lt] at tie nz
    exact nz (gone.2 y (List.mem_filter.mpr ⟨hy,decide_eq_true no⟩) test tie)
  have nix : tip (W) k∉(B).target := by
    rw [lt]
    exact (fromSlot a.annotation pkt (List.mem_append_right _ (List.mem_map.mpr
      ⟨_,current mk,rfl⟩))).2.1
  have test : useR ((B).active k) y := by
    rw [lb] at notin ne
    exact ⟨(covers a.annotation mk y).2.mp (decide_eq_true (notin.trans off.symm)),ne⟩
  rcases raw with ⟨hy,_,_,nz⟩|⟨ix,_,_,_⟩
  · rw [lt] at tie nz
    exact nz (gone.1 y hy test (by rw [reflectSep,tie,AddCommMonoid.add_comm]))
  exact nix ix

omit mk in
theorem imageShell (stable : Stable (B) M v) : (grove a).Shell (imageOf (B) v M) := by
  refine ⟨imageSym _ _ _,fun k m y off ne=>frontZero a pkt zero m busy p off ne,?_⟩
  intro k mk j mj
  apply Classical.byContradiction
  intro hit
  have tie := (imageSpec.mp hit).1
  change imageOf (B) v M (tip (W) k) (tip (W) j)≠0 at hit
  rw [framed a pkt stable (currentTip a mk) (currentTip a mj) tie] at hit
  exact noTip a.vault (currentTag a mk) (currentTag a mj)
    ((cross_touch a.vault.grounded.sparse _ _).mp hit)
end Boundary


#print axioms Boundary.imageShell
end PortChart.Exit
