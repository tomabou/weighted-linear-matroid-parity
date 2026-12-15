import PortChartBoundarySpan
/-! The actual unnormalized post-pivot board has neither tight
wrong-side row entries nor tight wrong-side column entries on fresh
gates. This is an equality-only result: strict entries need not vanish. -/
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
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (mk : k∈h.board.new)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "X₀" => shadow h.board side k
local notation "Y₀" => shadow h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

open ForestLine.CutShear
variable {R C V : List Nat} {m : Nat→Nat} {post : Nat→Lex P}
  (deck : TightTable (panel h.board side) A R C (bank h.board (!side)) V
     h.board.zones h.board.p h.board.cs v post m)
  (rows : R⊆bank h.board side)
  (my : y∈V)
  (keep : y∈bank h.board (!side) → v y=post y)
  (ad : h.board.zones k (copies h.board side k)=h.board.zones k y)
  (cost : h.board.amount (copies h.board (!side) k) y = -v (copies h.board (!side) k)+post y)

include a pkt busy p mk deck rows my keep ad cost


theorem vanish (md : (D)∈R) (mt : (T)∈C) (diff : y≠(D)) : A (T) y=0 := by
  have neq : (B).zones k (T) ≠ (B).zones k y := by
    rw [←ad]
    exact (foldSide a.annotation mk side).symm
  refine deck.silent (ports a.annotation mk).mem my md diff.symm ?_
    (fun x=>span (i:=x) a pkt busy p mk deck rows my keep ad cost) mt neq cost
  intro z mz away
  obtain ⟨x,o,c⟩:=originAt (deck.cols mz)
  have r : Origin (B) side (D) (X₀) (some k):=.copy mk
  rw [picture a.annotation r c,ite_eq_right]
  intro e
  exact away (((of_decide_eq_true e.1 : (B).zones k (D)=(B).zones k z)).symm.trans ad)

omit deck rows my keep ad cost in
theorem vanishCol (l : Left (B) M v m)
    (my₀ : y∈(B).cols) (use : useC ((B).active k) y)
    (eq : (B).amount ((B).active k).row y=amt (B) v ((B).active k).row+amt (B) v y) :
    M ((B).active k).row y=0 := by
  let b:=h.board
  have r : (b.active k).row∈b.Y++b.T :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
  have c : (b.active k).col∈b.X++b.C :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
  have inside : y∈contraZone b := List.mem_filter.mpr
    ⟨a.annotation.carryOver (List.mem_append_right _ my₀),decide_eq_true (a.annotation.plan.post _ my₀)⟩
  have same : b.zones k (copies b true k)=b.zones k y :=
    of_decide_eq_true ((covers a.annotation mk y).1.mpr use.1)
  refine vanish (side:=true) a pkt busy p mk (A:=M) l a.annotation.extendedCut.2.2.1
    inside ?_ same ?_ c r use.2
  · intro n
    have no : y∉b.src := fun t=>(List.nodup_append.mp a.annotation.grid).2.2 y t y n rfl
    have off : y∉b.target := a.annotation.plan.post _ my₀
    unfold amt PortChart.Boundary.moved col
    rw [ite_eq_right off,ite_eq_right no]
  have x:=(pkt.exchange.parts.choose_spec).2.symm.subset (List.mem_append_right _ r)
  have n:=pkt.exchange.fresh _ r
  have form : amt b v (b.active k).row= -v (b.active k).row := by
    unfold amt PortChart.Boundary.moved col
    rw [ite_eq_left x,ite_eq_right n]
  exact eq.trans (congrArg (·+amt b v y) form)

omit deck rows my keep ad cost in
theorem vanishRow (l : Right (B) M v m)
    (my₀ : y∈(B).rows) (use : useR ((B).active k) y)
    (eq : (B).amount y ((B).active k).col=amt (B) v y+amt (B) v ((B).active k).col) :
    M y ((B).active k).col=0 := by
  let b:=h.board
  have r : (b.active k).row∈b.Y++b.T :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
  have c : (b.active k).col∈b.X++b.C :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
  have inside : y∈b.target := List.mem_append_left _ my₀
  have same : b.zones k (copies b false k)=b.zones k y :=
    of_decide_eq_true ((covers a.annotation mk y).2.mpr use.1)
  have keep₀ : y∈b.src → v y=amt b v y := by
    intro n
    simp only [amt,PortChart.Boundary.moved,col,ite_eq_left n,ite_eq_left inside]
    grind only
  have ⟨x,n⟩:=source pkt.exchange a.annotation.sized.1 c
  have form : amt b v (b.active k).col= -v (b.active k).col := by
    unfold amt PortChart.Boundary.moved col
    rw [ite_eq_right n,ite_eq_left x]
  have cost₀ : b.amount (b.active k).col y= -v (b.active k).col+amt b v y := by
    rw [reflectSep b _ y,eq,form]
    grind only
  have h₀:=vanish (side:=false) a pkt busy p mk (A:=contra M) l a.annotation.extendedCut.2.2.2
    inside keep₀ same cost₀ r c use.2
  change -M y (b.active k).col=0 at h₀
  grind only

#print axioms vanish
#print axioms vanishCol
#print axioms vanishRow
end PortChart.Exit.Boundary
