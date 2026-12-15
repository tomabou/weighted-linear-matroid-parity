import BoardFluxTrail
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


local notation "T" => tip (W) k
theorem singleRhs (a : h.Contact sc u) (mk:k∈h.board.new) (v:Nat→Lex P) :
    Rhs (B) v k (T) (amt (B) v (T)) [T] (fun _=>1) := by
  intro i mi _
  obtain rfl:=List.mem_singleton.mp mi
  exact ⟨(grove a).tip _ mk,by rw [noSpan];grind only⟩

theorem singleWing (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes) (mk:k∈h.board.new) :
    QuietSide (B) v k (T) (amt (B) v (T)) [T] (fun _=>1) (imageOf (B) v M) := by
  intro l ml _ _
  apply zero_lin
  intro i mi
  obtain rfl:=List.mem_singleton.mp mi
  have e : imageOf (B) v M (T) (tip (W) l)=0 :=
    (imageShell a pkt zero busy p stable).blank _ mk _ ml
  rw [e]
  grind only

theorem exactWings (c:Chord b.amount (amt b v) x y ξ η xs ys α β)
    (mi:i∈xs) (ni:α i≠0) (mj:j∈ys) (nj:β j≠0)
    (tie:b.amount i j=amt b v i+amt b v j) :
    b.amount x i=ξ-amt b v i ∧ b.amount y j=η-amt b v j := by
  have := c.left.pay _ mi ni
  have := c.right.pay _ mj nj
  have := c.tri x i y
  have := c.tri i j y
  have := c.symm y j
  have := c.fee
  grind only

/-- A nonzero chord in the raw pivot produces a tight chord for the
    actual post-repair virtual table, even on the forgotten coordinates. -/
theorem transport (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes) (mk:k∈h.board.new)
    (d : Direct h.ledger j k) (e : Direct h.ledger n k)
    (r₁ : Rhs (B) v j x ξ xs α) (r₂ : Rhs (B) v n y η ys β)
    (q₁ : QuietSide (B) v j x ξ xs α (imageOf (B) v M))
    (q₂ : QuietSide (B) v n y η ys β (imageOf (B) v M))
    (fee : (B).amount x y = ξ+η)
    (nz : mix xs ys α β (reflected (B) M)≠0) :
    ∃N,Guarded h u routes M N v ∧ ∃i∈xs,α i≠0 ∧ ∃z∈ys,β z≠0 ∧
      Raw (B) N i z ∧ (B).amount i z=amt (B) v i+amt (B) v z := by
  obtain ⟨N,q,col,eq⟩:=slantTrail a pkt mk d e r₁ r₂ fee
    (replayStart a pkt zero stable busy p) imageColor q₁ q₂ (W).cs.reverse
  have final : Replay a M v (h.restarted u routes).desk.shelf N := by
    change Replay a M v (post h routes) N
    rw [postEq]
    exact q
  refine ⟨N,⟨Grid.retreat a pkt final.book final.shell.sym final.fees,final.fixed,
    Tucked.finalized a pkt final.agree final.shell.sym⟩,?_⟩
  have same : mix xs ys α β N = mix xs ys α β (reflected (B) M) :=
    eq.trans ((duet a r₁ r₂ fee).seedEq _ (fun _ _ z=>rawBound pkt (represented.mp z)))
  apply Classical.byContradiction
  intro no
  apply nz
  rw [←same]
  apply mixZero
  intro i mi ni z mz nz
  exact Classical.byContradiction (fun hit=>no ⟨i,mi,ni,z,mz,nz,
    col.usable final.shell.sym hit,final.fees _ _ hit⟩)
#print axioms singleWing

end Boundary


#print axioms Boundary.transport
end PortChart.Exit
