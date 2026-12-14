import BoardRadix
/-! Read a paired support from an endpoint's height. Determine selected
lines by a signed threshold walk and include exactly those dummy pairs
whose cuts contain selected real labels but do not contain the stalk.
In particular no post-pivot matching is supplied to the algorithm. -/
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


def readReal (sc : Scalars P) (u : Input F P) (w : Books P) (k i : Nat) :=
  let μ := H w i-Reopen.Gauge.start w k
  ends (((reader sc (grand u) (μ+μ).aux).reverse).map ParityCode.pair)

def recorded (w : Books P) (k : Nat) (R : List Nat) (j : Nat) : Bool :=
  !(w.sets j (w.stalk k)) && R.any (w.sets j)

def readWord (sc : Scalars P) (u : Input F P) (w : Books P) (k i : Nat) :=
  let R := readReal sc u w k i
  (R ++ ends ((w.cs.filter (recorded w k R)).map w.link)).erase (w.stalk k)

include p h mk d even free
theorem realPerm (mi : i∈L) (mat : Match (w.wires s.desk) (holes L i) m) :
    (reals u w k L).Perm (readReal sc u w k i) := by
  have e := p.code h mk d even free mi mat
  unfold Enc at e
  unfold readReal
  dsimp only
  rw [e,parsed,List.reverse_reverse]
  exact PortChartClosedPrice.pairMask even
    (List.nodup_append.mp ((p.paired h mk).nodup_iff.mp p.nd)).1
    (fun _ z=>(mem_reals.mp z).1) (fun _ me=>p.whole me)

omit h even free in
theorem realFlag (covered : Occupies u w (w.stalk k::L)) (mj : j∈w.cs)
    {R : List Nat} (r : (reals u w k L).Perm R) :
    included w k L j=recorded w k R j := by
  rw [included,recorded,Bool.eq_iff_iff,decide_eq_true_eq,Bool.and_eq_true,
    Bool.not_eq_true',List.any_eq_true]
  constructor
  · intro seen
    have off : w.sets j (w.stalk k)=false :=
      Bool.eq_false_iff.mpr (fun on=>p.anc mk d mj on seen)
    have t : tip w j∈Y := by
      unfold tip
      split
      · exact seen
      exact (p.saved j mj).1.mp seen
    obtain ⟨x,mx,a,inner⟩ := covered _ t
    exact ⟨off,x,r.mem_iff.mp (mem_reals.mpr ⟨a,mx⟩),inner _ mj (d.both mj).1⟩
  rintro ⟨off,x,mx,on⟩
  exact (p.saved j mj).2 x (mem_reals.mp (r.mem_iff.mpr mx)).2 off on

theorem readPerm (mi : i∈L) (mat : Match (w.wires s.desk) (holes L i) m)
    (covered : Occupies u w (w.stalk k::L)) : L.Perm (readWord sc u w k i) := by
  have r := p.realPerm h mk d even free mi mat
  have eq : w.cs.filter (included w k L)=w.cs.filter (recorded w k (readReal sc u w k i)) :=
    List.filter_congr (fun _ mj=>p.realFlag mk d covered mj r)
  have z := p.paired h mk
  rw [eq] at z
  have out := (z.trans (r.append_right _)).erase (w.stalk k)
  rw [List.erase_cons_head] at out
  exact out

#print axioms readPerm
end Slice
end PortChart.Exit
