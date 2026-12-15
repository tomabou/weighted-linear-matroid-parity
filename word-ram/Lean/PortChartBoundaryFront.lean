import PortChartBoundaryOne
import PortChartBoundaryRetreat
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

open ParityRank

theorem inverted (X : List Nat) (f g : Nat→F) :
    lin X (fun z=>f z*(-g z))= -lin X (fun z=>f z*g z) := by
  induction X with
  | nil => simp [lin];grind only
  | cons i X ih =>rw [cons_lin,cons_lin,ih]; grind only

theorem selectedTip (m : k∈b.new) :
    tip (reserve b) k ∈ (b.X++b.C)++(b.Y++b.T) := by
  rw [tip]
  split
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,current m,rfl⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,current m,rfl⟩))

include a pkt mk
theorem rawFront (zero : Zero (B) v) (y : Nat)
    (scope : (B).zones k y=false ∨ ∃l∈(B).new,y=tip (reserve (B)) l) :
    ((T₀)∈(B).X → y∈contraZone (B) →
      lin ((B).Y++(B).T) (fun j=>(B).installed (B).matching (T₀) j*M j y)=0) ∧
    ((T₀)∈(B).Y → y∈(B).target →
      lin ((B).X++(B).C) (fun j=>(B).installed (B).matching j (T₀)*M y j)=0) := by
  obtain ⟨m,l,r⟩:=tables a pkt zero
  have ann:=a.annotation
  have cut:=ParityAugPrice.on_path ann.d ann.plan
  have other : y∈(B).src → y∈(B).target ∨ y∉(B).src →
      (B).zones k y=false ∨ y∉(B).src := by
    intro row t
    rcases scope with out|⟨k,mk,rfl⟩
    · exact .inl out
    rcases List.mem_append.mp (selectedTip mk) with p|q
    · exact .inr (fun _=>(fromSlot ann pkt p).2.1 (t.resolve_right (fun n=>n row)))
    exact .inr (pkt.exchange.fresh _ q)
  have slot : y∈(B).beforeCols++(B).T → y∉(B).target →
      (B).zones k y=false := by
    intro col₀ off
    rcases scope with out|⟨k,mk,rfl⟩
    · exact out
    rcases List.mem_append.mp (selectedTip mk) with p|q
    · exact ((List.nodup_append.mp ann.grid).2.2 _ (ann.extendedCut.2.2.1 p) _ col₀ rfl).elim
    exact (off (into pkt q).1).elim
  have no : (T₀)≠y := by
    rcases scope with out|⟨l,ml,rfl⟩
    · intro eq
      exact Bool.false_ne_true (out.symm.trans (eq ▸ (oldEnds a mk).1))
    have sides : tip (reserve (B)) l=((B).active l).row ∨ tip (reserve (B)) l=((B).active l).col := by
      rw [tip];split
      · exact .inl rfl
      exact .inr rfl
    rcases sides with e|e
    · intro eq
      have sub := a.newTip mk
      change (T₀)∈(B).X++(B).Y at sub
      rw [eq,e] at sub
      rcases List.mem_append.mp sub with t|t
      · exact pkt.exchange.fresh _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,current ml,rfl⟩))
          (List.mem_append_left _ (cut.1 t))
      exact (List.nodup_append.mp (List.nodup_append.mp ann.grid).2.1).2.2
        _ (cut.2 t) _ (List.mem_map.mpr ⟨_,current ml,rfl⟩) rfl
    intro eq
    have sub := a.newTip mk
    change (T₀)∈(B).X++(B).Y at sub
    rw [eq,e] at sub
    rcases List.mem_append.mp sub with t|t
    · exact (List.nodup_append.mp ann.sized.1).2.2 _ (cut.1 t) _ (List.mem_map.mpr ⟨_,current ml,rfl⟩) rfl
    exact (List.nodup_append.mp ann.grid).2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,current ml,rfl⟩))
      _ (List.mem_append_left _ (cut.2 t)) rfl
  constructor
  · intro mt my
    have lhs:=TightTable.moved l _ (List.mem_append_left _ mt) _ my no
    rw [lhs]
    split
    · next col₀ =>
      have ny : y∉(B).target:=of_decide_eq_true (List.mem_filter.mp my).2
      have md : (D₀)∈(B).Y := by
        rcases gatePair a mk with ⟨_,ok,_⟩|⟨st,_,_⟩
        · exact ok
        exact ((List.nodup_append.mp ann.grid).2.2 _ (List.mem_append_left _ (cut.1 mt))
          _ (List.mem_append_left _ (cut.2 st)) rfl).elim
      have ne : y≠(D₀) := fun q=>ny (q.symm ▸ (into pkt (List.mem_append_left _ md)).1)
      exact Classical.byContradiction (fun hit=>Bool.false_ne_true ((slot col₀ ny).symm.trans
        (onlyTip (side:=true) a mk (cut.1 mt) col₀ ne hit)))
    rfl
  intro mt my
  have rhs:=TightTable.moved r _ (List.mem_append_left _ mt) _ my no
  have z : lin ((B).X++(B).C) (fun j=>(B).installed (B).matching j (T₀)*(-M y j))=0 := by
    refine rhs.trans ?_
    split
    · next row =>
      have md : (D₀)∈(B).X := by
        rcases gatePair a mk with ⟨st,_,_⟩|⟨_,ok,_⟩
        · exact ((List.nodup_append.mp ann.grid).2.2 _ (List.mem_append_left _ (cut.1 st))
            _ (List.mem_append_left _ (cut.2 mt)) rfl).elim
        exact ok
      have ne : y≠(D₀) := fun q=>(fromSlot ann pkt (List.mem_append_left _ md)).2.1 (q ▸ my)
      have out := (other row (.inl my)).resolve_right (fun n=>n row)
      exact Classical.byContradiction (fun hit=>Bool.false_ne_true (out.symm.trans
        (onlyTip (side:=false) a mk (cut.2 mt) row ne hit)))
    rfl
  rw [inverted] at z
  grind only

#print axioms inverted
#print axioms selectedTip
#print axioms rawFront
end PortChart.Exit.Boundary
