import BoardPageNeed
/-! Complete a local page by *all* interior dummy labels. Every new
pair is forced own-tip-first. This is a proof operation on the old
witness, not a post-exchange matching oracle. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false

theorem freshMem : x∈w.stalk k::tip w j::w.stalk j::L ↔ x∈Y ∨ Mark w j x := by
  simp only [marks,List.mem_cons]
  grind only

include p h
theorem fill (a : Ready w k j L) : Slice u s w k (tip w j::w.stalk j::L) := by
  have absent := p.missPair a.key a.miss
  have nj : tip w j≠w.stalk j := by
    intro eq
    exact Bool.false_ne_true ((h.escrow.stalk a.key).2.2.symm.trans
      ((congrArg (w.sets j) eq.symm).trans (h.escrow.tipData a.key).2))
  constructor
  · have nd := p.nd
    rw [List.nodup_cons] at nd
    have z := absent
    simp only [List.mem_cons] at z
    simp only [List.nodup_cons,List.mem_cons]
    grind only
  · intro x mx
    rcases List.mem_cons.mp mx with rfl|m
    · exact (h.escrow.tipData a.key).1
    rcases List.mem_cons.mp m with rfl|m
    · exact (h.escrow.stalk a.key).1
    exact p.axis m
  · intro x mx
    rcases List.mem_cons.mp mx with rfl|m
    · exact a.tipOn
    rcases List.mem_cons.mp m with rfl|m
    · exact a.budOn
    exact p.inner _ m
  · intro e me
    rw [freshMem,freshMem,or_iff_left (noMark h a.key (bothEnds me).1),
      or_iff_left (noMark h a.key (bothEnds me).2),p.real _ me]
  intro l ml
  constructor
  · by_cases same : j=l
    · subst l
      exact iff_of_true (freshMem.mpr (.inr (.inl rfl))) (freshMem.mpr (.inr (.inr rfl)))
    have noR : ¬Mark w j (w.link l).1 := fun a₁=>same (oneMark h a.key ml a₁ (.inl rfl))
    have noC : ¬Mark w j (w.link l).2 := fun a₁=>same (oneMark h a.key ml a₁ (.inr rfl))
    rw [freshMem,freshMem,or_iff_left noR,or_iff_left noC,(p.saved _ ml).1]
  intro x mx off on
  by_cases same : j=l
  · subst l;exact freshMem.mpr (.inr (.inl rfl))
  apply freshMem.mpr
  left
  rcases freshMem.mp mx with old|new
  · exact (p.saved _ ml).2 x old off on
  apply a.needed l ml same off
  rcases marks.mp new with rfl|rfl
  · have eq := mt (h.escrow.own l ml j a.key).mp (Ne.symm same)
    unfold Books.stalk at on
    unfold tip
    split <;> grind
  exact on

omit p h in
theorem size (p : Slice u s w k L) (sp : s.desk.shelf.axes.Nodup) :
    L.length≤s.desk.shelf.axes.length := by
  let f := fun x=>decide (x∈L)
  have perm : L.Perm (s.desk.shelf.axes.filter f) := by
    apply ParityInitBest.rearrange (List.nodup_cons.mp p.nd).2 (sp.filter _)
    intro x
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨fun m=>⟨p.axis m,m⟩,And.right⟩
  rw [perm.length_eq]
  exact List.length_filter_le _ _

omit p in
theorem padded (cab : Cabinet s w) (mk : k∈w.cs) (old : HasPage u s w k i) :
    ∃ L : List Nat,i∈L ∧ Slice u s w k L ∧ Unique (w.wires s.desk) (holes L i) ∧
    (∀x∈s.desk.shelf.D++s.desk.shelf.E,w.sets k x=true→x∈L) := by
  obtain ⟨L,mi,q,_,only⟩ := old
  suffices ∀ n : Nat,∀V : List Nat, i∈V → Slice u s w k V →
      Unique (w.wires s.desk) (holes V i) → s.desk.shelf.axes.length < n+V.length →
      ∃ T : List Nat,i∈T ∧ Slice u s w k T ∧ Unique (w.wires s.desk) (holes T i) ∧
        Filled s w k T from this (s.desk.shelf.axes.length+1) L mi q only (by omega)
  intro n
  induction n with
  | zero =>
    intro V _ P _ bad
    have le := P.size h.armed.ready.table.sparse.1
    omega
  | succ n ih =>
    intro V atV P A r
    cases eq : w.cs.find? (wanted w k V) with
    | none => exact ⟨V,atV,P,A,P.finished h mk cab eq⟩
    | some j =>
      have a := P.found h mk cab eq
      exact ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ atV)) (P.fill h a)
        (P.pasteDummy h cab a.key a.miss a.off atV A) (by simp only [List.length_cons];omega)

#print axioms padded
end Slice
end PortChart.Exit
