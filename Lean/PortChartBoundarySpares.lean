import PortChartBoundaryMates
import BoardFluxGoal
import BoardPageInverse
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

def Spare (b : Proposal F (Lex P)) (x : Nat) := ∀l∈b.new,x≠bud (reserve b) l

include a
theorem siteSpare (mx : x∈h.sites) : Spare (B) x := by
  have nd : (((B).X++(B).C)++((B).Y++(B).T)).Nodup:=ParityAugment.disjoint a.annotation.plan.labels
  obtain ⟨r,s,d⟩:=List.nodup_append.mp nd
  intro l ml eq
  have n : x∈(B).C++(B).T := by
    rw [eq,bud]
    split
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,current ml,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,current ml,rfl⟩)
  change x∈(B).X++(B).Y at mx
  rcases List.mem_append.mp mx with x₀|x₀ <;> rcases List.mem_append.mp n with y₀|y₀
  · exact (List.nodup_append.mp r).2.2 _ x₀ _ y₀ rfl
  · exact d _ (List.mem_append_left _ x₀) _ (List.mem_append_right _ y₀) rfl
  · exact d _ (List.mem_append_right _ y₀) _ (List.mem_append_left _ x₀) rfl
  exact (List.nodup_append.mp s).2.2 _ x₀ _ y₀ rfl

include busy p mk in
theorem tipSpare : Spare (B) (tip (R₀) k) := by
  intro l ml eq
  have kc : k∈(R₀).cs:=a.annotation.rosterOrder.mem_iff.mpr (a.visitedFee mk).1
  have lc : l∈(R₀).cs:=a.annotation.rosterOrder.mem_iff.mpr (a.visitedFee ml).1
  have old : Slice.Mark (R₀) l (tip (R₀) k) := by rw [eq];exact Slice.outer
  have e:=Slice.oneMark (a.restart busy p).present.base lc kc old Slice.innerTip
  subst l
  have ⟨out,inn⟩:=exclusive a.vault kc
  rw [eq,out] at inn
  contradiction

include mk in
theorem externalTip (d : Child (W) l k) : (B).zones l (tip (R₀) k)=false := by
  have s:=central a mk d d.key
  have e : (B).zones l (bud (W) l)=false :=
    ((W).oldZone (a:=h.front.desk) (a.phase.base.escrow.toNetwork.stalk d.key).1 l).trans
      ((Docket.originalContact a).both d.key).2.1
  exact s.symm.trans e

include pkt zero one guarded
theorem preStable (mx : x∈h.sites) (eq : m x=y) (spare : Spare (B) y) :
    Raw (B) N x y ∧ (B).amount x y=amt (B) v x+amt (B) v y := by
  have n : x∈((B).X++(B).C)++((B).Y++(B).T) := by
    change x∈(B).X++(B).Y at mx
    rcases List.mem_append.mp mx with r|q
    · exact List.mem_append_left _ (List.mem_append_left _ r)
    exact List.mem_append_right _ (List.mem_append_left _ q)
  have ⟨raw,cost⟩:=inversePair a pkt zero one n
  rw [eq] at raw cost
  refine ⟨guarded.kept raw cost ?_,cost⟩
  intro l ml
  have tag:=alignedPair a pkt zero one mx l (a.visitedFee ml).1
  rw [eq] at tag
  exact ⟨tag,siteSpare a mx l ml,spare l ml⟩

#print axioms siteSpare
#print axioms tipSpare
#print axioms externalTip
#print axioms preStable
end PortChart.Exit.Boundary
