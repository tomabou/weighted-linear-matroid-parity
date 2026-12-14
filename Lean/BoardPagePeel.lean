import BoardPageEmpty
/-! Erasing the deepest unpaid dummy does not break paired closure. -/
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

def retained (w : Books P) (j x : Nat) := !(x==tip w j || x==w.stalk j)

theorem remain : x∈L.filter (retained w j) ↔ x∈L ∧ ¬Mark w j x := by
  simp only [List.mem_filter,retained,marks,Bool.not_eq_true',Bool.or_eq_false_iff,
    beq_eq_false_iff_ne]
  grind only

theorem keepRoot (diff : j≠k) (h : Station sc u s w) (mk : k∈w.cs) (mj : j∈w.cs) :
    x∈w.stalk k::L.filter (retained w j) ↔ x∈w.stalk k::L ∧ ¬Mark w j x := by
  have no : ¬Mark w j (w.stalk k) := fun a=>diff (oneMark h mj mk a outer)
  rw [List.mem_cons,remain,List.mem_cons]
  grind only

include p h mk mj
theorem deplete (diff : j≠k) (sole : ∀ x∈L,w.sets j x=true→x=tip w j) :
    Slice u s w k (L.filter (retained w j)) := by
  constructor
  · apply List.nodup_cons.mpr
    have orig := List.nodup_cons.mp p.nd
    exact ⟨fun a=>orig.1 (remain.mp a).1,orig.2.filter _⟩
  · exact fun _ a=>p.axis (remain.mp a).1
  · exact fun _ a=>p.inner _ (remain.mp a).1
  · intro e me
    rw [keepRoot diff h mk mj,keepRoot diff h mk mj,and_iff_left (noMark h mj (bothEnds me).1),
      and_iff_left (noMark h mj (bothEnds me).2),p.real _ me]
  intro l ml
  by_cases eq : l=j
  · subst l
    constructor
    · rw [keepRoot diff h mk mj,keepRoot diff h mk mj]
      exact iff_of_false (fun a=>a.2 (.inl rfl)) (fun a=>a.2 (.inr rfl))
    intro x mx off yes
    rcases List.mem_cons.mp mx with rfl|m
    · exact False.elim (Bool.false_ne_true (off.symm.trans yes))
    have n := remain.mp m
    exact False.elim (n.2 (marks.mpr (.inr (sole x n.1 yes))))
  have noR : ¬Mark w j (w.link l).1 := fun a=>eq (oneMark h ml mj (.inl rfl) a)
  have noC : ¬Mark w j (w.link l).2 := fun a=>eq (oneMark h ml mj (.inr rfl) a)
  constructor
  · rw [keepRoot diff h mk mj,keepRoot diff h mk mj,and_iff_left noR,
      and_iff_left noC,(p.saved l ml).1]
  intro x mx off yes
  exact (keepRoot diff h mk mj).mpr
    ⟨(p.saved _ ml).2 x ((keepRoot diff h mk mj).mp mx).1 off yes,noR⟩

include seen
theorem smaller (diff : j≠k) : (L.filter (retained w j)).length<L.length := by
  have t := (p.selected mj innerTip).mpr seen
  have ne : tip w j≠w.stalk k := fun e=>diff (oneMark h mj mk innerTip (e.symm ▸ outer))
  have mt := (List.mem_cons.mp t).resolve_left ne
  have le := List.length_filter_le (retained w j) L
  have bad : (L.filter (retained w j)).length≠L.length := by
    intro eq
    have a := List.length_filter_eq_length_iff.mp eq _ mt
    simp [retained] at a
  omega

#print axioms deplete
end Slice
end PortChart.Exit
