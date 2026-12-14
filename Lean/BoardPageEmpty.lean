import BoardPagePin
/-! Detect exactly the visited dummy pairs not justified by selected real
labels. At a deepest such cut only its own tip remains inside. -/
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

open Reopen.Gauge (Settled exposed)
open Reopen.Gauge.Heritage (Child)
open Reopen (cabin cabin_iff)
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {r₁ r₂ z₁ z₂ : Nat} {n : Nat→Nat}
  (mj : j∈w.cs) (seen : (w.link j).1∈w.stalk k::L)
local notation "M" => (w.wires s.desk)
local notation "R" => (L.filter (w.sets j))
set_option maxHeartbeats 3600000


def wasted (u : Input F P) (w : Books P) (k : Nat) (L : List Nat) (j : Nat) :=
  included w k L j && !(reals u w k L).any (w.sets j)

theorem waste : wasted u w k L j=true ↔
    (w.link j).1∈w.stalk k::L ∧ ∀x∈reals u w k L,¬w.sets j x=true := by
  simp [wasted,included]

include h
theorem physical (mx : x∈s.desk.shelf.axes) :
    x∈ends (graph u) ∨ x∈s.desk.shelf.D++s.desk.shelf.E := by
  have q := grouping s.desk.shelf.B s.desk.shelf.N s.desk.shelf.D s.desk.shelf.E
  rw [h.armed.ready.table.part.mem_iff]
  exact List.mem_append.mp (q.mem_iff.mp mx)

include cab
theorem tipCovers (ml : l∈w.cs) (mj : j∈w.cs) (hit : Mark w j x)
    (on : w.sets l x=true) : w.sets l (tip w j)=true := by
  rcases marks.mp hit with rfl|rfl
  · have ne : j≠l := by
      rintro rfl
      exact Bool.false_ne_true ((h.escrow.stalk mj).2.2.symm.trans on)
    exact ((shell h cab).shared mj ml ne).symm.trans on
  exact on

include p mk
theorem paidReal (none : w.cs.reverse.find? (wasted u w k L)=Option.none) :
    Occupies u w (w.stalk k::L) := by
  intro x mx
  rcases physical h (p.allAxes h mk mx) with a|a
  · exact ⟨x,mx,a,fun _ _ h=>h⟩
  obtain ⟨j,mj,mark⟩ := named h a
  have exist : ∃y∈reals u w k L,w.sets j y=true := by
    apply Classical.byContradiction
    intro no
    exact List.find?_eq_none.mp none _ (List.mem_reverse.mpr mj) (waste.mpr
      ⟨(p.selected mj mark).mp mx,fun y my on=>no ⟨y,my,on⟩⟩)
  obtain ⟨y,my,on⟩ := exist
  have inside := mem_reals.mp my
  refine ⟨y,inside.2,inside.1,?_⟩
  intro l ml hit
  exact (docket h cab).below mj ml (tipCovers h cab ml mj mark hit) _ on

omit mk in
theorem lastPair (flag : w.cs.reverse.find? (wasted u w k L)=some j) :
    j∈w.cs ∧ (w.link j).1∈w.stalk k::L ∧
      ∀x∈L,w.sets j x=true → x=tip w j := by
  have mj := List.mem_reverse.mp (List.mem_of_find?_eq_some flag)
  have spent := waste.mp (List.find?_some flag)
  refine ⟨mj,spent.1,?_⟩
  intro x mx on
  rcases physical h (p.axis mx) with a|a
  · exact False.elim (spent.2 x (mem_reals.mpr ⟨a,List.mem_cons_of_mem _ mx⟩) on)
  obtain ⟨l,ml,mark⟩ := named h a
  by_cases same : l=j
  · subst l
    rcases marks.mp mark with e|e
    · exact False.elim (Bool.false_ne_true
        ((h.escrow.stalk mj).2.2.symm.trans (e ▸ on)))
    exact e
  have sub := (docket h cab).below ml mj (tipCovers h cab mj ml mark on)
  have spentL : wasted u w k L l=true := waste.mpr
    ⟨(p.selected ml mark).mp (List.mem_cons_of_mem _ mx),fun y a b=>spent.2 _ a (sub y b)⟩
  have mr := List.mem_reverse.mpr ml
  have ord := cab.top.order
  obtain ⟨_,first,last,eq,away⟩ := List.find?_eq_some_iff_append.mp flag
  rw [eq] at mr ord
  rcases List.mem_append.mp mr with early|late
  · exact False.elim (Bool.false_ne_true ((show wasted u w k L l=false from
      by simpa only [Bool.not_eq_true'] using away l early).symm.trans spentL))
  have rel := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact False.elim (rel l ((List.mem_cons.mp late).resolve_left same) sub)

#print axioms paidReal
#print axioms lastPair
end Slice
end PortChart.Exit
