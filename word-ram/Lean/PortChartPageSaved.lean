import PortChartPageGround

/-! Fully padded restricted minors carry every required inner
dummy pair, including direct children and unvisited deeper cuts. -/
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
variable {g : Tray F} {e : Nat×Nat}
theorem incident (a : Vault sc u g w) (mk : k∈w.cs) (mj : j∈w.cs)
    (inside : ∀x∈L,w.sets k x=true) (filled : ∀x∈g.D++g.E,w.sets k x=true→x∈L)
    (slot : Slice.Mark w j i) : i∈w.stalk k::L ↔ Below w.sets j k := by
  have live : i∈g.D++g.E := by
    obtain ⟨d,f⟩:=endsOf a mj
    rcases slot with rfl|rfl
    · exact List.mem_append_left _ d
    exact List.mem_append_right _ f
  by_cases eq : j=k
  · subst j
    have same : Below w.sets k k := fun _ h=>h
    apply iff_of_true _ same
    rcases Slice.marks.mp slot with rfl|rfl
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (filled _ live (exclusive a mk).2)
  have cell : w.sets k i = w.sets k (bud w j) := by
    rcases Slice.marks.mp slot with rfl|rfl
    · rfl
    exact (shared a mj mk eq).symm
  have off : i≠w.stalk k := by
    intro id
    have key : Slice.Mark w k i := Slice.marks.mpr (.inl id)
    obtain ⟨p,q⟩:=endsOf a mk
    obtain ⟨d,f⟩:=endsOf a mj
    have nd := (List.nodup_append.mp
      ((ParityLayout.grouping g.B g.N g.D g.E).nodup_iff.mp a.grounded.sparse.1)).2.1
    obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp nd
    rw [a.layout.1,dr,Books.ds,List.map_map] at rd
    rw [a.layout.2,dc,Books.ds,List.map_map] at cd
    rcases slot with rfl|rfl <;> rcases key with h|h
    · exact eq (Reopen.injection rd mj mk h)
    · exact ne _ d _ q h
    · exact ne _ p _ f h.symm
    exact eq (Reopen.injection cd mj mk h)
  rw [List.mem_cons,or_iff_right off]
  exact ⟨fun m=>((ancestors a mj mk).mp (cell.symm.trans (inside _ m))).2,
    fun sub=>filled _ live (cell.trans ((ancestors a mj mk).mpr ⟨eq,sub⟩))⟩

theorem saved (a : Vault sc u g w) (mk : k∈w.cs)
    (inside : ∀x∈L,w.sets k x=true) (filled : ∀x∈g.D++g.E,w.sets k x=true→x∈L) :
    ∀ j∈w.cs, ((w.link j).1∈w.stalk k::L ↔ (w.link j).2∈w.stalk k::L) ∧
    ∀ x∈w.stalk k::L,w.sets j (w.stalk k)=false → w.sets j x=true →
      (w.link j).1∈w.stalk k::L := by
  intro j mj
  have left := incident a mk mj inside filled (i:=(w.link j).1) (.inl rfl)
  refine ⟨left.trans (incident a mk mj inside filled (.inr rfl)).symm,?_⟩
  intro x mx off on
  apply left.mpr
  rcases List.mem_cons.mp mx with rfl|mx
  · exact False.elim (Bool.false_ne_true (off.symm.trans on))
  rcases a.top.lam j mj k mk with h|h|no
  · exact h
  · by_cases eq : k=j
    · subst j;exact h
    exact False.elim (Bool.false_ne_true (off.symm.trans ((ancestors a mk mj).mpr ⟨eq,h⟩)))
  exact False.elim (Bool.false_ne_true ((no _ on).symm.trans (inside _ mx)))

theorem afterLine (a : h.Contact sc u) (mv : v∈ends (graph u))
    (sl : Slice u h.front h.ledger k L) (mk : k∈h.board.cs) (mz : hole h v∈L)
    (perm : (L.erase (hole h v)).Perm (V₀++V₁))
    (m : Moved a.annotation k V₀ V₁ X Y) (me : e∈graph u) :
    e.1∈v::(X++Y) ↔ e.2∈v::(X++Y) := by
  obtain ⟨A,B⟩ := bothEnds me
  have f := transferPoint a A sl mv mk mz perm m
  have g := transferPoint a B sl mv mk mz perm m
  have cg := groundClosed a.phase.base mk sl
  have old := cg e me
  have used := a.closedPairs mk me
  have inc := (mateFacts a.phase.even mv).2.2 L cg
  have inV : v∈L := by unfold hole at mz; split at mz <;> grind only
  have vy : v∈h.cutReal k ↔ v∈h.walk := (crossed a mv).trans (and_iff_right (sl.inner v inV))
  obtain ⟨p,q,_⟩:=adjacent a.phase.even me
  have inv : mate (mate v)=v := by simp only [mate];omega
  have ab : e.1=v ↔ e.2=mate v := by grind only
  have ba : e.2=v ↔ e.1=mate v := by grind only
  simp only [List.mem_cons]
  grind only

#print axioms incident
#print axioms saved
#print axioms afterLine
end PortChart.Exit.Page
