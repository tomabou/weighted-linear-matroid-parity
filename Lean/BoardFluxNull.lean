import BoardFluxEigen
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


variable (stable : Stable h.board M v)
include a pkt zero busy p stable
theorem maskedNull (mj : j∈h.ledger.cs)
    (low : ∀i∈xs,α i≠0→(B).amount x i≤v x-amt (B) v i)
    (blank : j∈(B).new→bud (W) j∈xs→α (bud (W) j)=0)
    (full : ∀l∈(B).new,Orthogonal xs α (reflected (B) M) (tip (W) l)) :
    Null (B) v j x (v x) xs (fun i=>if (B).zones j i then α i else 0) M := by
  intro l ml lo fee
  refine Eq.trans (congr_lin _ ?_) (full _ ml)
  intro i mi
  dsimp only
  by_cases inside : (B).zones j i=true
  · rw [ite_eq_left inside]
  rw [ite_eq_right inside]
  by_cases ni : α i=0
  · rw [ni]
  have shell:=imageShell a pkt zero busy p stable
  have miss : i≠bud (W) l := by
    intro eq
    subst i
    by_cases same : l=j
    · subst l
      exact ni (blank ml mi)
    exact inside ((launchShare a mj ml same).symm.trans (lo _ ((grove a).tip _ ml)))
  have off : (B).zones l i=false := Bool.eq_false_iff.mpr (fun e=>inside (lo _ e))
  have sh : imageOf (B) v M i (tip (W) l)=0 :=
    (shell.sym _ _).trans (shell.front l ml i off miss)
  have van : reflected (B) M i (tip (W) l)=0 := by
    apply Classical.byContradiction
    intro nz
    have bound := rawBound pkt (represented.mp nz)
    have dis := allTri a x i (tip (W) l)
    have top := low i mi ni
    have tie : (B).amount i (tip (W) l)=amt (B) v i+amt (B) v (tip (W) l) := by grind only
    exact (imageSpec.mpr ⟨tie,represented.mp nz⟩) sh
  rw [van];grind only

omit a pkt zero busy p stable in
theorem leftQuiet (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
    (mj : j∈h.ledger.cs) (mx : x∈(B).src) (on : (B).zones j x=true)
    (diff : ∀l∈(B).new,x≠tip (W) l) :
    QuietSide (B) v j x (v x) (B).target (leftRay (B) j x) (imageOf (B) v M) := by
  apply startWing a pkt (leftRhs a pkt mx)
  exact maskedNull (α:=leftCoeff (B) x) a pkt zero busy p stable mj
    (fun _ m z=>leftCost a pkt mx m z) (fun v m=>closedLeft a v mx m on)
    (fun l ml=>leftFull a pkt ml mx (diff _ ml))

omit a pkt zero busy p stable in
theorem rightQuiet (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
    (mj : j∈h.ledger.cs) (my : y∈(B).beforeCols++(B).T) (on : (B).zones j y=true)
    (diff : ∀l∈(B).new,y≠tip (W) l) :
    QuietSide (B) v j y (v y) (contraZone (B)) (rightRay (B) j y) (imageOf (B) v M) := by
  apply startWing a pkt (rightRhs a pkt my)
  exact maskedNull (α:=rightCoeff (B) y) a pkt zero busy p stable mj
    (fun _ m z=>rightCost a pkt my m z) (fun v m=>closedRight a v my m on)
    (fun l ml=>rightFull a pkt ml my (diff _ ml))
#print axioms leftQuiet

end Boundary


#print axioms Boundary.rightQuiet
end PortChart.Exit
