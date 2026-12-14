import PortChartPageMatch

/-! Pull a deleted real endpoint back through an exchange. The correct
old hole is precisely the mate of the requested endpoint when its
line was toggled, and the same endpoint otherwise. -/
namespace PortChart.Exit.Page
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
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}

open ForestLine (mate)
open SinglePortStart PortController
variable {e : Nat×Nat}

theorem labels (even : u.m%2=0) (me : e∈graph u) :
    ∃j,e=pair j := by
  rcases List.mem_append.mp me with old|root
  · obtain ⟨j,_,eq⟩ := ParityPriceDigits.paired u e old
    exact ⟨j,eq⟩
  obtain ⟨j,_,eq⟩ := List.mem_map.mp root
  refine ⟨ParityPriceDigits.count u+j,eq.symm.trans ?_⟩
  rw [PortController.launchIndex u even]
  rfl

theorem adjacent (even : u.m%2=0) (me : e∈graph u) :
    mate e.1=e.2 ∧ mate e.2=e.1 ∧ e.1≠e.2 := by
  obtain ⟨j,rfl⟩ := labels even me
  simp only [mate,pair]
  omega

theorem mateFacts (even : u.m%2=0) (mv : v∈ends (graph u)) :
    mate v∈ends (graph u) ∧ v≠mate v ∧
    ∀L : List Nat,(∀e∈graph u,e.1∈L ↔ e.2∈L) → (v∈L ↔ mate v∈L) := by
  obtain ⟨e,me,side⟩ := ParityTight.ends_iff.mp mv
  obtain ⟨f,g,ne⟩ := adjacent even me
  obtain ⟨ml,mr⟩ := bothEnds me
  rcases side with rfl|rfl
  · rw [f];exact ⟨mr,ne,fun _ all=>all _ me⟩
  rw [g];exact ⟨ml,ne.symm,fun _ all=>(all _ me).symm⟩

theorem groundClosed (st : Station sc u s w) (mk : k∈w.cs)
    (sl : Slice u s w k L) : ∀e∈graph u,e.1∈L ↔ e.2∈L := by
  intro e me
  have noL : e.1≠w.stalk k := fun eq=>Slice.noMark st mk (bothEnds me).1
    (Slice.marks.mpr (.inl eq))
  have noR : e.2≠w.stalk k := fun eq=>Slice.noMark st mk (bothEnds me).2
    (Slice.marks.mpr (.inl eq))
  simpa only [List.mem_cons,or_iff_right noL,or_iff_right noR] using sl.real e me

theorem touchedReal (a : h.Contact sc u) (mi : i∈ends (graph u)) :
    i∈pivot h.board ↔ i∈h.walk := by
  have old : i∈live h.board := ((decks h).1.append (decks h).2).subset
    (Desk.realAxis (a.phase.base.armed.ready.table.part.subset mi))
  have no : i∉h.board.C++h.board.T := fun m=>(reserved a.annotation _ m).2 old
  rw [a.exact.2.2.1.mem_iff]
  change i∈(h.board.X++h.board.C)++(h.board.Y++h.board.T) ↔ _
  simp only [List.mem_append] at no ⊢
  grind only

theorem crossed (a : h.Contact sc u) (mi : i∈ends (graph u)) :
    i∈h.cutReal k ↔ h.ledger.sets k i=true ∧ i∈h.walk := by
  simp only [Harvest.cutReal,List.mem_filter,a.realZone mi,a.selectedReal,mi]
  grind only

def hole (h : Harvest F P) (v : Nat) := if v∈h.walk then mate v else v

theorem pulled (a : h.Contact sc u) (mv : v∈ends (graph u)) :
    hole h v∈ends (graph u) := by
  unfold hole
  split
  · exact (mateFacts a.phase.even mv).1
  exact mv

theorem transferPoint (a : h.Contact sc u) (mi : i∈ends (graph u))
    (sl : Slice u h.front h.ledger k L) (mv : v∈ends (graph u))
    (mk : k∈h.board.cs) (mz : hole h v∈L)
    (perm : (L.erase (hole h v)).Perm (V₀++V₁))
    (m : Moved a.annotation k V₀ V₁ X Y) :
    i∈X++Y ↔ i≠v ∧
      ((i∈L ∧ i∉h.cutReal k) ∨ (i∈h.cutReal k ∧ i∉L) ∨ i=v ∨ i=mate v ∧ v∈h.walk) := by
  have was := groundClosed a.phase.base mk sl
  obtain ⟨mh,ne,adj⟩ := mateFacts a.phase.even mv
  have op := adj L was
  have paired := adj (h.cutReal k) (fun _ me=>a.closedPairs mk me)
  have old : v∈L := by unfold hole at mz;split at mz <;> grind only
  have inc := sl.inner v old
  have go := (crossed (k:=k) a mv).trans (and_iff_right inc)
  have inside : i∈L → h.ledger.sets k i=true := fun q=>sl.inner _ q
  have ee := (List.nodup_cons.mp sl.nd).2
  rw [m i,a.annotation.S,a.realZone mi,←perm.mem_iff,ee.mem_erase_iff,touchedReal a mi]
  have key := crossed (k:=k) a mi
  unfold hole
  split <;> grind only

#print axioms labels
#print axioms adjacent
#print axioms mateFacts
#print axioms groundClosed
#print axioms touchedReal
#print axioms crossed
#print axioms pulled
#print axioms transferPoint
end PortChart.Exit.Page
