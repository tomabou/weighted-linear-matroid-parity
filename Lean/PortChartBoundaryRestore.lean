import PortChartBoundaryDown
/-! Iterating along strictly nested retired gates terminates without
any cardinality assumption about a single old cut. -/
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

variable {N : Nat→Nat→F}

include a pkt
theorem liveHeight (live : i∈(B).rows++(B).cols) :
    H (reserve (B)) i=amt (B) v i-dep i := by
  have ax:=(rackAxes (B)).mem_iff.mpr live
  change (B).signed i-depth (mask (B)) (B).p (PortChart.Exit.roster (B)) i = _
  rw [depthPerm _ _ _ a.annotation.rosterOrder]
  have same (L : List Nat) : depth (mask (B)) (B).p L i=depth (B).zones (B).p L i := by
    induction L with
    | nil => rfl
    | cons l ls ih => rw [depth,depth,maskAxis _ _ ax,ih]
  rw [same]
  exact (congrArg (·-dep i) (pkt.final _ live)).symm

def Relay (h : Harvest F P) (N : Nat→Nat→F) (v : Nat→Lex P) (k y : Nat) :=
  Raw h.board N (bud h.ledger k) y ∧
    h.board.amount (bud h.ledger k) y = amt h.board v (bud h.ledger k)+amt h.board v y

include mk
theorem restoreCore
    (send : ∀ l∈(B).new, Below (W).sets l k → (B).zones l y=false →
      Relay h N v l y →
      ∃ i∈((B).X++(B).C)++((B).Y++(B).T),(B).zones l i=true ∧
        Touch ((B).installed (B).matching) (tip (W) l) i ∧
        Raw (B) N i y ∧ (B).amount i y=amt (B) v i+amt (B) v y)
    (off : (B).zones k y=false) (hit : Raw (B) N (D₀) y)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    ∃i∈(B).rows++(B).cols,(B).zones k i=true ∧ Raw (B) N i y ∧
      (B).amount i y=amt (B) v i+amt (B) v y ∧ H (reserve (B)) i=H (W) (T₀) := by
  let bad := fun l=>l∈(B).new ∧ Below (W).sets l k ∧ Relay h N v l y
  have head : bad k:=⟨mk,fun _ x=>x,hit,fee⟩
  have some : ∃l∈(W).cs.reverse,bad l:=⟨k,List.mem_reverse.mpr (a.visitedFee mk).1,head⟩
  obtain ⟨l,_,⟨ml,sub,path⟩,small⟩:=firstBad a.cards.shape.order some
  have unseen : (B).zones l y=false := Bool.eq_false_iff.mpr
    (fun q=>Bool.false_ne_true (off.symm.trans (sub _ q)))
  obtain ⟨i,mi,on,bond,raw,cost⟩:=send l ml sub unseen path
  have good : i∈(B).rows++(B).cols := by
    apply Classical.byContradiction
    intro nope
    obtain ⟨j,mj,ne,next,rfl⟩:=droppedDown a ml mi on bond nope
    have j₀ : bad j:=⟨mj,fun _ x=>sub _ (next _ x),raw,cost⟩
    exact ne (small _ (List.mem_reverse.mpr (a.visitedFee mj).1) j₀ next)
  have ok : (B).zones k i=true:=sub _ on
  refine ⟨i,good,ok,raw,cost,?_⟩
  rw [liveHeight a pkt good,←(oldPaid a pkt mk).2]
  have x:=scale a mk ok off
  have y₀:=raised a pkt mk off fee
  grind only

omit a pkt mk in
theorem restoreAfter (a : h.Contact sc u) (pkt : Packet h.board M v)
    (ret : Retreat h N v) (_both : Double h.front.desk.shelf h.ledger)
    (mk : k∈h.board.new)
    (off : (B).zones k y=false) (spare : y≠bud (reserve (B)) k)
    (hit : Raw (B) N (D₀) y)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    ∃i∈(B).rows++(B).cols,(B).zones k i=true ∧ Raw (B) N i y ∧
      (B).amount i y=amt (B) v i+amt (B) v y ∧ H (reserve (B)) i=H (W) (T₀) := by
  refine restoreCore a pkt mk ?_ off hit fee
  intro l ml sub away z
  have ne : y≠bud (reserve (B)) l := by
    by_cases eq:l=k
    · subst l; exact spare
    intro same
    have inside :=otherBud a mk ml eq sub
    exact Bool.false_ne_true (off.symm.trans ((congrArg ((B).zones k) same).trans inside))
  exact echo a pkt ml ret away ne z.1 z.2

omit a pkt mk in
theorem restore (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero (B) v) (_both : Double h.front.desk.shelf h.ledger)
    (mk : k∈h.board.new)
    (off : (B).zones k y=false)
    (hit : Raw (B) M (D₀) y)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    ∃i∈(B).rows++(B).cols,(B).zones k i=true ∧ Raw (B) M i y ∧
      (B).amount i y=amt (B) v i+amt (B) v y ∧ H (reserve (B)) i=H (W) (T₀) := by
  exact restoreCore a pkt mk (fun _ ml _ away z=>turn a pkt ml zero away z.1 z.2) off hit fee

#print axioms liveHeight
#print axioms restoreCore
#print axioms restoreAfter
#print axioms restore
end PortChart.Exit.Boundary
