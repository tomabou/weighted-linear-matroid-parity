import BoardPageSelectPair
import BoardPageCopyArm
import PortChartBoundaryNormalize
import PortChartBoundaryAxis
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


open ParityRank

theorem diagonalOnly {X Y R C:List Nat} {N : Nat→Nat→F} {m : Nat→Nat}
    (ex : Exchange X Y R C) (bas : Basis (column X M) X Y) (nx : X.Nodup)
    (prd : ∀L,Product X Y L M N) (one : Only M R C m) (mx:x∈R) : N (m x) x≠0 := by
  obtain ⟨old,off⟩:=source ex nx mx
  have hit : mv (column X M) Y (fun a=>column Y N a x) x≠0 := by
    rw [←colProd prd bas.2.1 old x]
    simp [column,old]
    exact Ne.symm Field.zero_ne_one
  obtain ⟨i,mi,xn,ix⟩ := occurs hit
  have il : i≠x := fun e=>off (e ▸ mi)
  obtain ⟨fresh,xe⟩ := (rowProject old xn).resolve_left il
  have em : N i x≠0 := by simpa [column,off] using ix
  obtain ⟨_,l,r⟩:=ex.parts
  have mc : i∈C := (List.mem_append.mp (r.subset mi)).resolve_left
    (fun z=>fresh (l.symm.subset (List.mem_append_left _ z)))
  rw [forced ex bas nx prd mx mc off em xe one]
  exact em

variable {m:Nat→Nat}
  (zero:Zero h.board v)
  (one:Only (h.board.installed h.board.matching) (h.board.X++h.board.C) (h.board.Y++h.board.T) m)
local notation "B" => h.board

include a pkt zero one
theorem inverseLeft (mx : x∈(B).X++(B).C) :
    Raw (B) M x (m x) ∧ (B).amount x (m x)=amt (B) v x+amt (B) v (m x) := by
  have moved := diagonalOnly pkt.exchange pkt.basis a.annotation.sized.1 pkt.prod one mx
  obtain ⟨pre,post⟩ := source pkt.exchange a.annotation.sized.1 mx
  have cy := (one.1.row x mx).1
  have ni := pkt.exchange.fresh _ cy
  have my := pkt.exchange.parts.choose_spec.2.symm.subset (List.mem_append_right _ cy)
  refine ⟨.inl ⟨my,List.mem_append_left _ pre,post,moved⟩,?_⟩
  have prices : ParityCopyDual.Good ((B).installed (B).matching) ((B).X++(B).C)
      ((B).beforeCols++(B).T) (B).amount v :=
    fun _ mi=>pkt.fe _ (a.annotation.extendedCut.2.2.1 mi)
  have pos : ∀k∈(B).cs,0<(B).p k := a.paid
  have ⟨sum,same⟩:=flat pos prices a.annotation.extendedCut.2.2.2
    (ParityAugment.disjoint a.annotation.plan.labels) one zero mx
  unfold amt PortChart.Boundary.moved col
  rw [ite_eq_right post,ite_eq_left pre,ite_eq_left my,ite_eq_right ni,Proposal.amount,sameSep same,
    ParityPivotDual.diagonal]
  grind only

theorem inversePair (mx : x∈((B).X++(B).C)++((B).Y++(B).T)) :
    Raw (B) M x (m x) ∧ (B).amount x (m x)=amt (B) v x+amt (B) v (m x) := by
  rcases List.mem_append.mp mx with l|r
  · exact inverseLeft a pkt zero one l
  have q:=one.1.col _ r
  have e:=inverseLeft a pkt zero one q.1
  rw [q.2] at e
  exact ⟨e.1.swap,by rw [reflectSep,e.2,AddCommMonoid.add_comm]⟩
end Boundary


#print axioms Boundary.inversePair
end PortChart.Exit
