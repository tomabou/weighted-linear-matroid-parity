import BoardVolumeRead
/-! Isolate the exact residual BR4 assertion as a pointwise
existence proposition. Recovered rows come from the comparison
algorithm, not from the existential witness. -/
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

open PortController (tagged grand)
open ForestLine (coeff)
open ParityGrowth (sign)
open ParityDefect (single)
open ParityPriceRead (Enc)
open ParityPivotDual (col)
open SinglePortStart
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  (even : u.m%2=0) (free : Free u s.desk s.mark)


def HasPage (u : Input F P) (s : Frontline F P) (w : Books P) (k i : Nat) : Prop :=
  ∃ L : List Nat,i∈L ∧ Slice u s w k L ∧ Occupies u w (w.stalk k::L) ∧
    Unique (w.wires s.desk) (holes L i)

def At (u : Input F P) (s : Frontline F P) (w : Books P) (k i : Nat) (L : List Nat) : Prop :=
  Volume u s.desk w i (w.stalk k) L ∧ Occupies u w (w.stalk k::L) ∧ ∀ x∈L,w.sets k x=true

theorem tracked (v : At u s w k i L) : HasPage u s w k i :=
  ⟨L,v.1.here,ofVolume v.1 v.2.2,v.2.1,v.1.only⟩

include p
theorem reordered (q : L.Perm K) : Slice u s w k K := by
  have both := q.cons (w.stalk k)
  refine ⟨both.nodup_iff.mp p.nd,fun _ a=>p.axis (q.mem_iff.mpr a),
    fun _ a=>p.inner _ (q.mem_iff.mpr a),?_,?_⟩
  · intro e me
    rw [←both.mem_iff,←both.mem_iff,p.real _ me]
  intro j mj
  exact ⟨both.mem_iff.symm.trans (((p.saved j mj).1).trans both.mem_iff),
    fun x a off on=>both.mem_iff.mp ((p.saved j mj).2 x (both.mem_iff.mpr a) off on)⟩

include h mk
theorem volume (mi : i∈L) (only : Unique (w.wires s.desk) (holes L i)) :
    Volume u s.desk w i (w.stalk k) L :=
  ⟨mi,p.nd,p.axis,fun _ x=>h.escrow.loc.block k mk _ _ (p.inner _ x) (p.inner _ mi),
    p.real,p.saved,only⟩

omit p in
theorem extracted (d : Docket w) (even : u.m%2=0) (free : Free u s.desk s.mark)
    (q : HasPage u s w k i) : At u s w k i (readWord sc u w k i) := by
  obtain ⟨L,mi,A,occ,only⟩ := q
  obtain ⟨_,M,_⟩ := show Unique (w.wires s.desk) (holes L i) from only
  have eq := A.readPerm h mk d even free mi M occ
  have B := A.reordered eq
  refine ⟨B.volume h mk (eq.mem_iff.mp mi) ?_,occ.permuted (eq.cons _),B.inner⟩
  have same : holes (readWord sc u w k i) i=holes L i := by
    funext x
    simp only [holes,eq.mem_iff]
  rw [same]
  exact only

#print axioms extracted
end Slice
end PortChart.Exit
