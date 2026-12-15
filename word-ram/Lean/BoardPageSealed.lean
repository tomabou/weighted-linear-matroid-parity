import BoardPageLoose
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

variable (sub : Slice u s w j K)
local notation "D" => (w.stalk j::K)

variable (child : Child w j k) (on : w.sets j x=true)
  (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
  (hit : (w.wires s.desk).edge x y)


include p h mk cab mj pos mi q
theorem secure (on : w.sets j i=true) (mx : holes L i x) (inside : w.sets j x=true) :
    w.sets j (m x)=true := by
  rcases cab.top.lam _ mk _ mj with kj|jk|no
  · exact kj _ (p.inner _ (q.maps _ mx).1)
  · have seen := p.descSeen h mk mj jk mi on
    have restricted := p.selfReduced h mk cab mj seen pos q on mi
    exact (List.mem_filter.mp
      (restricted.maps _ ⟨List.mem_filter.mpr ⟨mx.1,inside⟩,mx.2⟩).1).2
  exact False.elim (Bool.false_ne_true ((no _ (p.inner _ mi)).symm.trans on))

omit q mi mj pos
include sub child on out
theorem isolated (mx : x∈K) (my : y∈L) (off : ∀z∈L,w.sets j z=false)
    (left : Match M (holes K x) m) (right : Match M (holes L y) n)
    (l : Nat) (ml : l∈w.cs) (paid : 0<w.q l) :
    (w.sets l x=true ↔ w.sets l y=true) ∨
      ((∀i,holes K x i→w.sets l i=true→w.sets l (m i)=true) ∧
       (∀i,holes L y i→w.sets l i=true→w.sets l (n i)=true)) := by
  have outsideX (lx : w.sets l x=true) (ly : w.sets l y=false) : Below w.sets l j := by
    rcases cab.top.lam j child.key l ml with jl|lj|no
    · rcases cab.top.lam k mk l ml with kl|lk|dis
      · exact False.elim (Bool.false_ne_true (ly.symm.trans (kl _ out.1)))
      · rcases child.direct _ ml jl lk with rfl|rfl
        · exact fun _ h=>h
        exact False.elim (Bool.false_ne_true (ly.symm.trans out.1))
      exact False.elim (Bool.false_ne_true ((dis _ (child.below _ on)).symm.trans lx))
    · exact lj
    exact False.elim (Bool.false_ne_true ((no _ on).symm.trans lx))
  have insideY (lx : w.sets l x=false) (ly : w.sets l y=true) :
      ∀z,w.sets j z=true→w.sets l z=false := by
    rcases cab.top.lam j child.key l ml with jl|lj|no
    · exact False.elim (Bool.false_ne_true (lx.symm.trans (jl _ on)))
    · exact False.elim (Bool.false_ne_true (out.2.1.symm.trans (lj _ ly)))
    exact no
  by_cases same : w.sets l x=w.sets l y
  · exact .inl (by rw [same])
  right
  cases lx : w.sets l x with
  | false =>
    have ly : w.sets l y=true := by cases e : w.sets l y <;> grind only
    exact ⟨fun _ hi yes=>False.elim
      (Bool.false_ne_true ((insideY lx ly _ (sub.inner _ hi.1)).symm.trans yes)),
      fun _ hi yes=>p.secure h mk cab ml paid my right ly hi yes⟩
  | true =>
    have ly : w.sets l y=false := by cases e : w.sets l y <;> grind only
    exact ⟨fun _ hi yes=>sub.secure h child.key cab ml paid mx left lx hi yes,
      fun _ hi yes=>False.elim
        (Bool.false_ne_true ((off _ hi.1).symm.trans (outsideX lx ly _ yes)))⟩

#print axioms isolated
end Slice
end PortChart.Exit
