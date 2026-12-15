import BoardFluxTogether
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


def Untipped (h:Harvest F P) (x:Nat) := ∀l∈h.board.new,x≠tip h.ledger l

theorem rawAxis {G:ParityBR.Graph Nat} (ann:Annotated b G) (raw:Raw b N x y) : x∈surround b := by
  rcases raw with ⟨_,m,_⟩|⟨m,_⟩
  · exact m
  exact (divide ann).symm.subset (List.mem_append_right _ m)

include a
theorem discarded (mx:x∈surround (B)) (old:x∉(B).rows++(B).cols) :
    ∃l∈(B).new,Slice.Mark h.ledger l x := by
  apply thrown a _ old
  have base : x∈(B).B++(B).N → x∈(B).B'++(B).N' :=
    fun m=>a.annotation.plan.labels.live.symm.subset m
  simp only [surround,Proposal.src,Proposal.X,Proposal.Y,Proposal.beforeRows,
    Proposal.beforeCols,Proposal.rows,Proposal.cols,List.mem_append] at mx base old ⊢
  grind only

theorem underBud (mj:j∈h.ledger.cs) (ml:l∈(B).new)
    (inside:(B).zones j (bud h.ledger l)=true) :
    Below (B).zones l j ∧ (B).zones j (bud (W) l)=true := by
  have d:=Docket.originalContact a
  have lc:=(a.visitedFee ml).1
  have yes:h.ledger.sets j (bud h.ledger l)=true :=
    (h.ledger.oldZone (a:=h.front.desk) (a.onShelf (a.newBud ml)) j).symm.trans inside
  have ne:l≠j:=by
    rintro rfl
    exact Bool.false_ne_true ((d.both lc).2.1.symm.trans yes)
  have ti:h.ledger.sets j (tip h.ledger l)=true := by
    have same:h.ledger.sets j (bud h.ledger l)=h.ledger.sets j (tip h.ledger l):=
      Classical.byContradiction (fun e=>ne (((d.door lc mj).mp e).symm))
    exact same.symm.trans yes
  have sub:=beforeLow (h:=h) (d.below lc mj ti)
  exact ⟨sub,(launchShare a mj ml ne).symm.trans (sub _ ((grove a).tip _ ml))⟩

include pkt both
theorem shifted (ret:Retreat h N v) (mj:j∈h.ledger.cs)
    (inside:(B).zones j x=true) (outside:(B).zones j y=false)
    (safe:Untipped h x) (raw:Raw (B) N x y)
    (fee:(B).amount x y=amt (B) v x+amt (B) v y) :
    ∃i∈(B).rows++(B).cols,(B).zones j i=true ∧ Raw (B) N i y ∧
      (B).amount i y=amt (B) v i+amt (B) v y := by
  by_cases old:x∈(B).rows++(B).cols
  · exact ⟨x,old,inside,raw,fee⟩
  obtain ⟨l,ml,m⟩:=discarded a (rawAxis a.annotation raw) old
  have eq := (Slice.marks.mp m).resolve_right (safe _ ml)
  subst x
  obtain ⟨sub,ext⟩:=underBud a mj ml inside
  have off:(B).zones l y=false:=Bool.eq_false_iff.mpr
    (fun on=>Bool.false_ne_true (outside.symm.trans (sub _ on)))
  have ne:y≠bud (W) l:=by
    rintro rfl
    exact Bool.false_ne_true (outside.symm.trans ext)
  obtain ⟨i,mi,on,hit,tie,_⟩:=restoreAfter a pkt ret both ml off ne raw fee
  exact ⟨i,mi,sub _ on,hit,tie⟩

end Boundary


#print axioms Boundary.shifted
end PortChart.Exit
