import WordGaugeChild
import WordFieldLink
import WordField
/-! PortDoorPanel and PortDoorSquare projection for the release controller:
only the logical chart is needed; physical names are arbitrary. -/
namespace PortChart.Exit.Doorway.Resident
open Lean.Grind ParityNonzero
variable {F : Type} [Field F] {A B : Nat → Nat → F} {R C r c : List Nat} {m n : Nat → Nat}

theorem change (o : Only A R C m)
    (eq : ∀ i ∈ R, ∀ j ∈ C, B i j = A i j)
    (fn : ∀ i ∈ R++C, n i = m i) : Only B R C n := by
  constructor
  · constructor
    · intro i hi
      obtain ⟨a,b,d⟩ := o.1.row i hi
      rw [fn i (List.mem_append.mpr (.inl hi)),fn _ (List.mem_append.mpr (.inr a)),
          eq _ hi _ a]
      exact ⟨a,b,d⟩
    · intro i hi
      obtain ⟨a,b⟩ := o.1.col i hi
      rw [fn i (List.mem_append.mpr (.inr hi)),fn _ (List.mem_append.mpr (.inl a))]
      exact ⟨a,b⟩
  · intro f hf i hi
    rw [fn _ (List.mem_append.mpr (.inl hi))]
    refine o.2 f ⟨?_,hf.col⟩ i hi
    intro j hj
    obtain ⟨z,t,v⟩ := hf.row j hj
    rw [← eq _ hj _ z]
    exact ⟨z,t,v⟩

theorem inside (o : Only A R C m) (nd : (R++C).Nodup)
    (rs : r ⊆ R) (cs : c ⊆ C)
    (closed : ∀ i ∈ r++c, m i ∈ r++c) : Only A r c m := by
  have split := (List.nodup_append.mp nd).2.2
  have row : ∀ i ∈ r, m i ∈ c := by
    intro i hi
    exact (List.mem_append.mp (closed i (List.mem_append.mpr (.inl hi)))).resolve_left
      (fun z => split _ (rs z) _ (o.1.row _ (rs hi)).1 rfl)
  have col : ∀ i ∈ c, m i ∈ r := by
    intro i hi
    exact (List.mem_append.mp (closed i (List.mem_append.mpr (.inr hi)))).resolve_right
      (fun z => split _ (o.1.col _ (cs hi)).1 _ (cs z) rfl)
  refine ⟨⟨fun i hi => ⟨row _ hi,(o.1.row _ (rs hi)).2⟩,
    fun i hi => ⟨col _ hi,(o.1.col _ (cs hi)).2⟩⟩,?_⟩
  intro f hf i hi
  let g := fun j => if j∈r++c then f j else m j
  have gi : ∀ j ∈ r++c, g j = f j := fun j hj => ite_eq_left hj
  have go : ∀ j, j ∉ r++c → g j = m j := fun j hj => ite_eq_right hj
  have other : ∀ j, j ∉ r++c → m (m j)=j → m j ∉ r++c := by
    intro j no inv bad
    exact no (inv ▸ closed _ bad)
  rw [← gi _ (List.mem_append.mpr (.inl hi))]
  refine o.2 g ?_ _ (rs hi)
  constructor
  · intro j hj
    by_cases e : j ∈ r++c
    · have hj' := (List.mem_append.mp e).resolve_right (fun z => split _ hj _ (cs z) rfl)
      obtain ⟨p,q,t⟩ := hf.row j hj'
      rw [gi _ e,gi _ (List.mem_append.mpr (.inr p))]
      exact ⟨cs p,q,t⟩
    · have p := o.1.row _ hj
      rw [go _ e,go _ (other _ e p.2.1)]
      exact p
  · intro j hj
    by_cases e : j ∈ r++c
    · have hj' := (List.mem_append.mp e).resolve_left (fun z => split _ (rs z) _ hj rfl)
      obtain ⟨p,q⟩ := hf.col j hj'
      rw [gi _ e,gi _ (List.mem_append.mpr (.inl p))]
      exact ⟨rs p,q⟩
    · have p := o.1.col _ hj
      rw [go _ e,go _ (other _ e p.2)]
      exact p

#print axioms change
#print axioms inside

end PortChart.Exit.Doorway.Resident

namespace PortChart.Exit.Doorway.Resident
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}

local notation "Y" => (s.desk.s.entry (bud h.board.w k))

theorem raw (v : Door h k L) :
    Only s.desk.shelf.M (s.desk.shelf.chosenRows (L.erase Y))
      (s.desk.shelf.chosenCols (L.erase Y)) (doorRead s.desk.shelf L Y) := by
  let z := s.desk.shelf
  let R := L.erase Y
  have nd := v.nd.erase Y
  have sub : R ⊆ z.axes := fun i mi => h.rowOrder.mem_iff.mpr
    (v.reach _ (List.mem_of_mem_erase mi)).1
  have sp := h.armed.ready.live.sparse
  have part : R.Perm (z.chosenRows R ++ z.chosenCols R) := by
    rw [Shelf.rowList,Shelf.colList]
    exact ParityBare.parts (B:=z.rows) (N:=z.cols) sub sp.1 nd
  have nov := part.nodup_iff.mp nd
  have equal : stays L (· = Y) = (fun i => i∈z.chosenRows R ++ z.chosenCols R) := by
    funext i
    exact propext (Iff.trans (show stays L (· = Y) i ↔ i∈R by
      rw [show R=L.erase Y by rfl,v.nd.mem_erase_iff];exact and_comm) part.mem_iff)
  have old := v.unique
  rw [equal] at old
  obtain ⟨m,_,only⟩ :=
    ParityAugment.forced h.escrow.support (Shelf.exactRectangle sp R) nov old
  exact change only (fun _ _ _ _ => rfl) (ForestSquare.recoverEq nov only)

structure Panel (q : Tiles) (z : ForestLine.Executable.Shelf F) (rows cols : List Nat) : Prop where
  nd : (rows++cols).Nodup
  row : rows ⊆ z.rows
  col : cols ⊆ z.cols
  exact : ∀ i, i∈rows++cols ↔ i∈q.ports ∧ i≠q.g

theorem panelSize {z : ForestLine.Executable.Shelf F} (v : Panel q z rows cols) (a : q.Layout G) :
    (rows++cols).length ≤ 2*q.units.length+1 := by
  have sub : rows++cols ⊆ q.ports := fun i hi => ((v.exact i).mp hi).1
  exact Nat.le_trans (ParityForecast.distinct_cost v.nd sub) a.size

theorem clipped (v : Door h k L) (a : q.Layout G)
    (cells : q.cells=L) (gate : q.g=Y) (mate : q.mate=doorRead s.desk.shelf L Y)
    (p : Panel q s.desk.shelf rows cols)
: Only s.desk.shelf.M rows cols q.mate := by
  let z := s.desk.shelf
  let R := L.erase Y
  have live (i : Nat) (hi : i∈rows++cols) : i∈R := by
    rw [show R=L.erase Y by rfl,v.nd.mem_erase_iff,←gate,←cells]
    obtain ⟨m,n⟩ := (p.exact _).mp hi
    exact ⟨n,(Tiles.listed.mp m).1⟩
  have sub : R ⊆ z.axes := fun i mi => h.rowOrder.mem_iff.mpr
    (v.reach _ (List.mem_of_mem_erase mi)).1
  have sp := h.armed.ready.live.sparse
  have part : R.Perm (z.chosenRows R ++ z.chosenCols R) := by
    rw [Shelf.rowList,Shelf.colList]
    exact ParityBare.parts (B:=z.rows) (N:=z.cols) sub sp.1 (v.nd.erase Y)
  have rs : rows ⊆ z.chosenRows R := by
    rw [Shelf.rowList]
    exact fun i hi => List.mem_filter.mpr ⟨p.row hi,decide_eq_true (live i (List.mem_append.mpr (.inl hi)))⟩
  have cs : cols ⊆ z.chosenCols R := by
    rw [Shelf.colList]
    exact fun i hi => List.mem_filter.mpr ⟨p.col hi,decide_eq_true (live i (List.mem_append.mpr (.inr hi)))⟩
  have o := raw v
  rw [←mate] at o
  refine inside o (part.nodup_iff.mp (v.nd.erase Y)) rs cs ?_
  intro i hi
  obtain ⟨m,n⟩ := (p.exact _).mp hi
  exact (p.exact _).mpr ⟨a.closed m n,(a.matching.maps i ⟨(Tiles.listed.mp m).1,n⟩).2⟩

#print axioms raw
#print axioms panelSize
#print axioms clipped

end PortChart.Exit.Doorway.Resident

