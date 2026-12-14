import BoardFluxTyped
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


variable (d : Direct h.ledger j k) (e : Direct h.ledger n k)
  (r₁ : Rhs h.board v j x ξ xs α) (r₂ : Rhs h.board v n y η ys β)
  (fee : h.board.amount x y = ξ+η)
  (rep : Replay a M v g N) (col : Colored h.board N)
  (q₁ : QuietSide h.board v j x ξ xs α N)
  (q₂ : QuietSide h.board v n y η ys β N)

include a r₁ r₂ fee
theorem duet : Chord (B).amount (amt (B) v) x y ξ η xs ys α β :=
  ⟨allTri a,reflectSep (B),fee,r₁.ridge,r₂.ridge⟩

include pkt mk d e rep col q₁ q₂
theorem slantTurn (ml : l∈(B).new) (pv:Pivot g (W) l r) :
    ∃A,Replay a M v (clear g (W) l r) A ∧ Colored (B) A ∧
      QuietSide (B) v j x ξ xs α A ∧ QuietSide (B) v n y η ys β A ∧
      mix xs ys α β A=mix xs ys α β N := by
  have sh := rate a pkt ml pv
  refine ⟨_,replayTurn a pkt rep ml pv,nextColor a pkt rep col ml pv,
    nextWing a mk d r₁ q₁ rep.shell rep.fees ml sh,
    nextWing a mk e r₂ q₂ rep.shell rep.fees ml sh,?_⟩
  exact (duet a r₁ r₂ fee).pull sh rep.fees
    (safeWing a mk d r₁ q₁ rep.shell ml
      (fun _ m z=>(keyLow a mk e).2 _ (r₂ _ m z).1) r)
    (safeWing a mk e r₂ q₂ rep.shell ml
      (fun _ m z=>(keyLow a mk d).2 _ (r₁ _ m z).1) r)

theorem slantVisit (l:Nat) :
    ∃A,Replay a M v (visit (W) (selector h) g l) A ∧ Colored (B) A ∧
      QuietSide (B) v j x ξ xs α A ∧ QuietSide (B) v n y η ys β A ∧
      mix xs ys α β A=mix xs ys α β N := by
  by_cases ml : l∈(B).new
  · unfold visit
    cases selector h g l with
    | none => exact ⟨_,rep,col,q₁,q₂,rfl⟩
    | some r =>
      dsimp only
      split
      next hit=>exact slantTurn a pkt mk d e r₁ r₂ fee rep col q₁ q₂ ml (Reopen.Gauge.test.mp hit)
      exact ⟨_,rep,col,q₁,q₂,rfl⟩
  rw [show visit (W) (selector h) g l=g from Spine.untouched ml]
  exact ⟨_,rep,col,q₁,q₂,rfl⟩

theorem slantTrail (ks:List Nat) :
    ∃A,Replay a M v (traverse (W) (selector h) g ks) A ∧ Colored (B) A ∧
      mix xs ys α β A=mix xs ys α β N := by
  induction ks generalizing g N with
  | nil => exact ⟨_,rep,col,rfl⟩
  | cons l ls ih =>
    obtain ⟨A,step,cc,u₁,u₂,eq⟩:=slantVisit a pkt mk d e r₁ r₂ fee rep col q₁ q₂ l
    obtain ⟨X,out,co,rest⟩:=ih step cc u₁ u₂
    exact ⟨_,out,co,rest.trans eq⟩

end Boundary


#print axioms Boundary.slantTrail
end PortChart.Exit
