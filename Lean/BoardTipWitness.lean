import BoardTip
/-!
A stored balanced, nonsingular waiting minor suffices for existence
of an interior replacement, even without uniqueness of the matching.
At an old real gate this uses the same Waiting invariant as local
reconstruction. The determinant is not computed by the endpoint scan.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual ParityShieldTerm
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j l k x g : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P}
  [LE P] [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P}

theorem tipWitness (v : RebuildPrices.Feasible b.w b.cs b.M b.p)
    (h : Waiting b k g) : ∃ j, TipEdge b k g j := by
  obtain ⟨X,Y,w,_⟩ := h
  have shape := w.foot
  have member : tip b.w k ∈ X++Y :=
    (shape.stored k shape.parent _ (RebuildMove.tipSlot b.w k)).mpr
      (RebuildMove.sides shape.parent).1
  obtain ⟨es,align,col,nz⟩ := ParityShieldDet.choose w.det
  have bal := w.gap
  unfold RebuildMove.cost ParityProgressShape.gap at bal
  have eq : price b.p.a (X++Y) = floorCost b.w.S b.p.q b.cs (X++Y) := by grind only
  obtain ⟨hit,_⟩ := saturated v.nonneg eq align (fun e he => v.dual _ _ (nz e he))
  obtain ⟨e,me,eqt⟩ := ParityTight.ends_iff.mp (align.mem_iff.mpr member)
  have row := List.mem_append_left Y (col e me).1
  have column := List.mem_append_right X (col e me).2
  have distinct : e.1 ≠ e.2 :=
    (List.nodup_append.mp (List.nodup_cons.mp shape.nd).2).2.2 _ (col _ me).1 _ (col _ me).2
  have notg : ∀ i ∈ X++Y, i ≠ g :=
    fun i hi same => (List.nodup_cons.mp shape.nd).1 (same ▸ hi)
  rcases eqt with q|q
  · refine ⟨e.2,shape.panel column,shape.inside _ (List.mem_cons_of_mem _ column),
      (fun h => distinct (h.trans q).symm),notg _ column,?_⟩
    rw [q]
    exact ⟨.inl (nz _ me),(hit e me).symm⟩
  refine ⟨e.1,shape.panel row,shape.inside _ (List.mem_cons_of_mem _ row),
    (fun h => distinct (h.trans q)),notg _ row,?_⟩
  rw [q,ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact ⟨.inr (nz _ me),(hit e me).symm⟩

omit [LE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem rightPrice (ds : Displays (s.tick δ) b) (top : Face s b k)
    (br : Border (retired b k m) b k) (edge : TipEdge b k g j) :
    (s.tick δ).desk.s.g.h j = (s.tick δ).desk.s.g.h (bud b.w k) := by
  have inB := List.mem_append_right (ends b.w.G) (slotEnd m (RebuildMove.budSlot b.w k))
  exact (ds.height j edge.1).trans
    ((tipPrice br top.top edge.2.1 edge.2.2.2.2.2).trans (ds.height _ inB).symm)

variable [DecidableEq F] [DecidableLE P]

def accepts (s : Log F P) (w : World) (k g j : Nat) : Bool :=
  let u := s.desk.s.g.h j
  let v := s.desk.s.g.h (bud w k)
  w.S k j && decide (j ≠ tip w k ∧ j ≠ g ∧ u ≤ v ∧ v ≤ u ∧
      (s.desk.shelf.M (tip w k) j ≠ 0 ∨ s.desk.shelf.M j (tip w k) ≠ 0))

def locate (s : Log F P) (w : World) (k g : Nat) :=
  w.panel.find? (accepts s w k g)

omit [OrderedAdd P] in
theorem locateOk (ds : Displays (s.tick δ) b) (top : Face s b k)
    (br : Border (retired b k m) b k) (exist : ∃ j, TipEdge b k g j) :
    ∃ j, locate (s.tick δ) b.w k g = some j ∧ j ≠ g ∧
      j ∈ (retired b k m).w.panel ∧ b.w.S k j = true ∧
      Touch s.desk.shelf.M (tip b.w k) j ∧
      (s.desk.bump δ).s.g.h j = (s.desk.bump δ).s.g.h (bud b.w k) := by
  unfold locate
  cases h : b.w.panel.find? (accepts (s.tick δ) b.w k g) with
  | none =>
    obtain ⟨j,edge⟩ := exist
    have price := rightPrice ds top br edge
    obtain ⟨live,inside,ne,ng,hit,_⟩ := edge
    apply False.elim
    apply List.find?_eq_none.mp h j live
    unfold accepts
    rw [Bool.and_eq_true,decide_eq_true_eq,ds.matrix]
    exact ⟨inside,ne,ng,(by rw [price]; exact Std.le_refl _),(by rw [price]; exact Std.le_refl _),hit⟩
  | some j =>
    have yes := List.find?_some h
    unfold accepts at yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨inside,ne,ng,le,ge,hit⟩ := yes
    exact ⟨j,rfl,ng,survives m (List.mem_of_find?_eq_some h) inside ne,inside,hit,
      Std.le_antisymm le ge⟩

theorem redirectAll (ds : Displays (s.tick δ) b) (top : Face s b k)
    (br : Border (retired b k m) b k) (exist : ∃ j, TipEdge b k g j)
    (v : s.desk.LiveState sc) (pos : 0 < δ) :
    ∃ j, locate (s.tick δ) b.w k g = some j ∧ j ≠ g ∧ j ∈ (retired b k m).w.panel ∧
      b.w.S k j = true ∧
      ∀ x, s.desk.s.g.role x = .plus →
        s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k) →
        let i := s.desk.s.gate (s.desk.s.g.block x)
        Touch (retired b k m).M j i ∧ BoardHeight.h (retired b k m) j +
          BoardHeight.h (retired b k m) i = 0 := by
  obtain ⟨j,take,ng,keep,inside,hit,eq⟩ := locateOk ds top br exist
  have live := insidePanel br.toExt keep
  refine ⟨j,take,ng,keep,inside,?_⟩
  intro x sx pa
  exact child v pos ds br sx pa (top.keepGate v ds m sx pa) keep hit
    (top.minus v ds m inside live) (top.block _ live inside) eq

#print axioms tipWitness
#print axioms locateOk
#print axioms redirectAll
end BoardCalendar
