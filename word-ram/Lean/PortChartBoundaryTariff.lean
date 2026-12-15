import PortChartBoundaryFace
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
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

include a mk
theorem oldCharge (off : (B).zones k y=false) :
    (B).amount (T₀) y=(B).amount (D₀) y+(B).p k := by
  have kc:=(a.visitedFee mk).1
  have et:= (W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk))
  have ed:= (W).oldZone (a:=h.front.desk) (a.onShelf (a.newBud mk))
  have mark (l) (ml : l∈(B).cs) (ne : l≠k) :
      (B).zones l (D₀)=(B).zones l (T₀) := by
    change (W).zones h.front.desk.vacant l ((W).stalk k)=(W).zones h.front.desk.vacant l (T₀)
    rw [et,ed]
    exact Classical.byContradiction (fun e=>ne (((Docket.originalContact a).door kc ml).mp e))
  have ⟨on₀,off₀⟩:=oldEnds a mk
  have outcome (L : List Nat) (sub : L⊆(B).cs) (nd : L.Nodup) :
      sep (B).zones (B).p L (T₀) y=sep (B).zones (B).p L (D₀) y+
        if k∈L then (B).p k else 0 := by
    induction L with
    | nil => simp only [sep,List.not_mem_nil,ite_false,AddCommMonoid.add_zero]
    | cons l L ih =>
      have e:=ih (fun _ m=>sub (List.mem_cons_of_mem _ m)) (List.nodup_cons.mp nd).2
      rw [sep,sep,e]
      by_cases same:l=k
      · subst l
        have := (List.nodup_cons.mp nd).1
        simp only [on₀,off,off₀,List.mem_cons] 
        grind only
      have q:=mark _ (sub List.mem_cons_self) same
      simp only [q,List.mem_cons]
      grind only
  have z:=outcome (B).cs (fun _ e=>e) (Docket.originalContact a).nd
  rw [ite_eq_left kc] at z
  exact z

theorem scale (on : (B).zones k i=true) (off : (B).zones k y=false) :
    (B).amount i y-dep i=(B).amount (T₀) y-dep (T₀) := by
  have gate : ∃s,(B).zones k (copies (B) s k)=false := by
    have z:=foldSide a.annotation mk true
    by_cases q₀ : (B).zones k (copies (B) true k)=false
    · exact ⟨true,q₀⟩
    exact ⟨!true,by grind only⟩
  obtain ⟨s₀,q₀⟩:=gate
  rw [budDist a mk q₀ on off,budDist a mk q₀ (oldEnds a mk).1 off]
  grind only

include pkt
theorem oldPaid :
    v (T₀)+v (D₀)=(B).p k ∧ v (T₀)-dep (T₀)=H (W) (T₀) := by
  have kc:=(a.visitedFee mk).1
  have z:= (Docket.originalContact a).both kc
  have look {x : Nat} (sx : x∈h.sites) :
      v x=(W).p x ∧ v x-dep x=H (W) x := by
    have h₁ (s₀) (r : x∈originalList (B) s₀) :
        v x=(W).p x ∧ v x-dep x=H (W) x := by
      have i : Origin (B) s₀ x x none:=.first r
      exact ⟨pkt.initial _ (i.old a.annotation),baseHeight a pkt i (fun _ _ yes=>yes)⟩
    have ax:=ParityAugPrice.on_path a.annotation.d a.annotation.plan
    have mx : x∈(B).X++(B).Y:=sx
    rcases List.mem_append.mp mx with r|c
    · exact h₁ true (ax.1 r)
    exact h₁ false (ax.2 c)
  obtain ⟨t,ht⟩:=look (a.newTip mk)
  have d:= (look (a.newBud mk)).1
  exact ⟨by rw [t,show v (D₀)=(W).p (D₀) from d]; exact z.2.2,ht⟩

theorem raised (off : (B).zones k y=false)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    (B).amount (T₀) y=v (T₀)+amt (B) v y := by
  have old : amt (B) v (D₀)= -v (D₀) := by
    have m : (D₀)∈(B).X++(B).Y:=a.newBud mk
    rcases List.mem_append.mp m with x|z
    · have ⟨left,right⟩:=source pkt.exchange a.annotation.sized.1 (List.mem_append_left _ x)
      unfold amt PortChart.Boundary.moved col
      rw [ite_eq_right right,ite_eq_left left]
    have hit : (D₀)∈(B).Y++(B).T:=List.mem_append_left _ z
    have left:=pkt.exchange.fresh _ hit
    have right:=pkt.exchange.parts.choose_spec.2.symm.subset (List.mem_append_right _ hit)
    unfold amt PortChart.Boundary.moved col
    rw [ite_eq_left right,ite_eq_right left]
  have sum:=(oldPaid a pkt mk).1
  rw [oldCharge a mk off,fee,old]
  grind only

#print axioms oldCharge
#print axioms scale
#print axioms oldPaid
#print axioms raised
end PortChart.Exit.Boundary
