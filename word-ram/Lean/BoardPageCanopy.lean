import BoardPageInner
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

variable (pos : 0<w.q j) (mi : i∈L) (q : Match (w.wires s.desk) (holes L i) m)
  (both : Double s.desk.shelf w) (live : Settled sc u s.desk.shelf w routes j)


variable (even : u.m%2=0) (free : Free u s.desk s.mark)
  (occ : Occupies u w (w.stalk k::L)) (N : Match (w.wires s.desk) (holes L i) n)


def OpenEdge (w : Books P) (k x y : Nat) := ∀ j, Child w j k→w.sets j x=true→w.sets j y=false

theorem OpenEdge.swap (e : OpenEdge w k x y) : OpenEdge w k y x :=
  fun j c a=>Bool.eq_false_iff.mpr fun b=>Bool.false_ne_true ((e j c b).symm.trans a)

include cab d mk
theorem canopy (mj : j∈w.cs) (sub : Below w.sets j k) (ne : j≠k) :
    ∃l,Child w l k ∧ Below w.sets j l := by
  let wanted (l : Nat) := !(l==k) && w.sets k (tip w l) && w.sets l (tip w j)
  cases flag : w.cs.find? wanted with
  | none =>
    have yes := (d.both mj).1
    exact False.elim (List.find?_eq_none.mp flag j mj (by simp [wanted,ne,yes,sub _ yes]))
  | some l =>
    have ml := List.mem_of_find?_eq_some flag
    have data : (l≠k ∧ w.sets k (tip w l)=true) ∧ w.sets l (tip w j)=true :=
      by simpa [wanted] using List.find?_some flag
    have jl := d.below mj ml data.2
    refine ⟨l,⟨ml,data.1.1,d.below ml mk data.1.2,?_⟩,jl⟩
    intro r mr lr rk
    by_cases e : r=l
    · exact .inl e
    by_cases f : r=k
    · exact .inr f
    have yes : wanted r=true := by
      simp [wanted,f,rk _ (d.both mr).1,lr _ data.2]
    have ord := List.pairwise_reverse.mp cab.top.order
    obtain ⟨_,first,last,eq,away⟩ := List.find?_eq_some_iff_append.mp flag
    rw [eq] at mr ord
    rcases List.mem_append.mp mr with early|late
    · exact False.elim (Bool.false_ne_true ((show wanted r=false from by simpa only [Bool.not_eq_true'] using away _ early).symm.trans yes))
    have rel := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
    exact False.elim (rel _ ((List.mem_cons.mp late).resolve_left e) lr)

theorem shared (on : w.sets k x=true) (yes : w.sets k y=true) (e : OpenEdge w k x y)
    (mj : j∈w.cs) : w.sets j (tip w k)=true ↔ w.sets j x=true ∧ w.sets j y=true := by
  constructor
  · intro a
    exact ⟨d.below mk mj a _ on,d.below mk mj a _ yes⟩
  rintro ⟨a,b⟩
  rcases cab.top.lam k mk j mj with down|up|no
  · exact down _ (d.both mk).1
  · by_cases same : j=k
    · subst j;exact (d.both mk).1
    obtain ⟨l,c,sub⟩ := canopy mk d cab mj up same
    exact False.elim (Bool.false_ne_true ((e _ c (sub _ a)).symm.trans (sub _ b)))
  exact False.elim (Bool.false_ne_true ((no _ on).symm.trans a))

#print axioms shared
end Slice
end PortChart.Exit
