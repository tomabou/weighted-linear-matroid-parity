import PortChartBoundaryGate
/-! Any deleted old-tip term lying on a supporting chord must come
from a true old donor.  A bud-to-tip term would turn back across a
positive cut and is excluded by the strict beeline inequality. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}

open ForestLine.CutShear (triangle strict)
open ParityTight (sep_symm)

include a pkt mk
theorem aim (mx : x∈originalList (B) side) (gate : (T₀)∈gates (B) side)
    (weight : wing (B) side j x (T₀)≠0) (off : (B).zones k y=false)
    (pay : (B).amount x y=v x+amt (B) v y)
    (edge : (B).amount (T₀) y=amt (B) v (T₀)+amt (B) v y) :
    Pivot h.front.desk.shelf (W) k x := by
  have ann:=a.annotation
  obtain ⟨b₀,g₀,g₁,_,g₂⟩:=tipGate a pkt mk
  have eq : side=b₀ := by
    by_cases same : side=b₀
    · exact same
    have rev : b₀=(!side) := by cases b₀ <;> cases side <;> grind only
    rw [rev] at g₁
    exact (oppositeGate _ _ gate g₁).elim
  subst b₀
  have X : Origin (B) side x x none:=.first mx
  have T : Origin (B) (!side) (T₀) (T₀) none:=.first g₀
  have ⟨inside,pay₀⟩:=wingRhs (k:=j) a pkt X.banked _ gate weight
  have hit:= (wingTip a mx g₀ inside).mp weight
  have kc:=(a.visitedFee mk).1
  have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
  have on : (B).zones k x=true := by
    cases h₀ : (B).zones k x
    · have diff : (B).zones k (T₀)≠(B).zones k y :=
        fun e=>Bool.false_ne_true (off.symm.trans (e.symm.trans (oldEnds a mk).1))
      have bad:=strict nn kc (a.paid _ kc) (h₀.trans off.symm) diff
      unfold Proposal.amount at pay pay₀ edge
      grind only
    rfl
  have e : (B).amount x (T₀)=v x+v (T₀) := by
    have tri : (B).amount x y≤(B).amount x (T₀)+(B).amount (T₀) y:=
      triangle (S:=(B).zones) nn _ _ _
    grind only
  rw [pkt.initial x (X.old ann),pkt.initial _ (T.old ann)] at e
  refine ⟨kc,(oldMask a X k).symm.trans on,hit.symm,?_⟩
  rw [sep_symm,AddCommMonoid.add_comm]
  exact ((W).zonesSep (a:=h.front.desk) (baseAxis a X) (baseAxis a T)).symm.trans e

omit pkt mk in
theorem oppositeOld (mx : (T₀)∈originalList (B) (!side))
    (rx : Touch h.front.desk.shelf.M (T₀) r) :
    r∈originalList (B) side := by
  have e:=(directOld a mx rx).1
  simpa only [Bool.not_not] using e

include p prior both
theorem stepTip (quiet : Hushed h N v) (fees : Tight (B).amount (amt (B) v) N)
    (old : Pivot h.front.desk.shelf (W) k x)
    (open₀ : exposed h.front.desk.shelf (W) k x) (off : (B).zones k y=false)
    (spare : y≠bud (R₀) k) (hit : Raw (B) N (T₀) y) :
    ∃r,Pivot h.front.desk.shelf (W) k r ∧ (B).amount r y=v r+amt (B) v y ∧
    ∃side,r∈originalList (B) side ∧ ∃i∈gates (B) side,
      wing (B) side k r i≠0 ∧ i≠(T₀) ∧ Raw (B) N i y := by
  obtain ⟨r,donor,shy⟩:=secondDonor a p prior old open₀
  obtain ⟨b₀,g₀,g₁,nd,_⟩:=tipGate a pkt mk
  have rx:=oppositeOld a g₀ donor.hit
  have silent:=silentPass a pkt both rx donor shy
  have bill:=tipStart a pkt mk donor off (tagged fees hit)
  have lo := (oldMask a (Origin.first rx) k).trans donor.inside
  have law:=quiet k mk b₀ _ rx lo silent _ off spare bill
  have coeff:=(wingTip a rx g₀ (oldEnds a mk).1).mpr donor.hit.symm
  obtain ⟨i,mi,ne,nz,rep⟩:=different nd law g₁ coeff (represented.mpr hit)
  exact ⟨r,donor,bill,b₀,rx,i,mi,nz,ne,represented.mp rep⟩

#print axioms aim
#print axioms oppositeOld
#print axioms stepTip
end PortChart.Exit.Boundary
