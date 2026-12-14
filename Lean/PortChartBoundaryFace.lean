import PortChartBoundaryNormalize
import PortChartBoundaryRelay
import BoardPageSelectPair
/-! Installed copies cannot create exterior hits on an old tip:
a copy of the only possible old neighbour is on the wrong side. -/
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
theorem oldEnds : (B).zones k (T₀)=true ∧ (B).zones k (D₀)=false := by
  have kc:=(a.visitedFee mk).1
  have z:= (Docket.originalContact a).both kc
  have m:=a.onShelf (a.newTip mk)
  have n:=a.onShelf (a.newBud mk)
  exact ⟨((W).oldZone (a:=h.front.desk) m _).trans z.1,
    ((W).oldZone (a:=h.front.desk) n _).trans z.2.1⟩

theorem onlyTip (mt : (T₀)∈originalList (B) side)
    (mx : x∈bank (B) (!side)) (ne : x≠(D₀)) (hit : panel (B) side (T₀) x≠0) :
    (B).zones k x=true := by
  have kc:=(a.visitedFee mk).1
  have on:=(oldEnds a mk).1
  have off : (B).zones k x=false ∨ (B).zones k x=true := by cases (B).zones k x <;> simp
  rcases off with off|yes
  · obtain ⟨y,d,c⟩:=originAt mx
    have r : Origin (B) side (T₀) (T₀) none:=.first mt
    have ⟨_,h₀,_,support⟩:=distance a.annotation kc r c on off hit
    have touch : Touch h.front.desk.shelf.M (T₀) y := by
      cases side
      · exact .inr support
      exact .inl support
    have eq : y=(D₀):=Slice.gateOnly a.phase.base ⟨a.cards.shape,a.cards.secure⟩ kc
      ((oldMask a c k).symm.trans h₀) touch
    cases c with
    | first => exact (ne eq).elim
    | @copy l ml =>
      have same : (B).zones l (copies (B) (!side) l)=(B).zones l (T₀) := by
        rw [picture a.annotation r (.copy ml)] at hit
        split at hit
        · next q=> exact of_decide_eq_true q.2
        contradiction
      have lc:=(a.visitedFee ml).1
      have diff : (W).sets l (D₀)≠(W).sets l (T₀) := by
        change (W).sets l ((W).stalk k)≠(W).sets l (T₀)
        rw [←(W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk)) l,
          ←(W).oldZone (a:=h.front.desk) (a.onShelf (a.newBud mk)) l]
        change (B).zones l (D₀)≠(B).zones l (T₀)
        rw [←same,←eq]
        exact (splitMasks a.annotation ml (!side)).symm
      have e:=((Docket.originalContact a).door kc lc).mp diff
      subst l
      exact (Bool.false_ne_true (off.symm.trans (same.trans on))).elim
  exact yes

theorem gatePair :
    ((T₀)∈(B).X ∧ (D₀)∈(B).Y ∧ panel (B) true (T₀) (D₀)≠0) ∨
    ((T₀)∈(B).Y ∧ (D₀)∈(B).X ∧ panel (B) false (T₀) (D₀)≠0) := by
  have h₀:=(Slice.gateBond a.phase.base ⟨a.cards.shape,a.cards.secure⟩ (a.visitedFee mk).1).1
  have mt : (T₀)∈(B).X++(B).Y := a.newTip mk
  have md : (D₀)∈(B).X++(B).Y := a.newBud mk
  have loc:=ParityAugPrice.on_path a.annotation.d a.annotation.plan
  have grid:=a.annotation.grid
  have no (x : Nat) (e : x∈(B).beforeRows) (f : x∈(B).beforeCols) :=
    (List.nodup_append.mp grid).2.2 x (List.mem_append_left _ e) x (List.mem_append_left _ f) rfl
  have sides {i j : Nat} (hit : (B).M i j≠0) (hi : i∈(B).X++(B).Y) (hj : j∈(B).X++(B).Y) :
      i∈(B).X ∧ j∈(B).Y ∧ (B).installed (B).matching i j≠0 := by
    have ⟨r,c⟩:=a.phase.base.armed.ready.live.sparse.2 _ _ hit
    have i₀ : i∈(B).beforeRows := by
      change i∈(B).B++((B).D++(B).U)
      exact ((List.Perm.refl _).append (swapOrder h.front.desk.shelf.D h.walk)).subset r
    have j₀ : j∈(B).beforeCols := by
      change j∈(B).N++((B).E++(B).W)
      exact ((List.Perm.refl _).append (swapOrder h.front.desk.shelf.E h.walk)).subset c
    exact ⟨(List.mem_append.mp hi).resolve_right (fun u=> no _ i₀ (loc.2 u)),
      (List.mem_append.mp hj).resolve_left (fun u=> no _ (loc.1 u) j₀),
      by rw [Boundary.inside a.annotation i₀ j₀];exact hit⟩
  rcases h₀ with r|r
  · exact .inl (sides r mt md)
  have ⟨e,f,g⟩:=sides r md mt
  exact .inr ⟨f,e,g⟩

#print axioms oldEnds
#print axioms onlyTip
#print axioms gatePair
end PortChart.Exit.Boundary
