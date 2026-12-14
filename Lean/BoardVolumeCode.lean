import BoardVolumeReal
import BoardGaugeFee
import PortChartShiftPrice
/-! The exact signed line subset of a paired witness is intrinsic to
its open endpoint, even when matching multiplicity is unknown. -/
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


theorem mem_reals : x∈reals u w k L ↔ x∈ends (graph u) ∧ x∈Y := by
  simp [reals]

include p
theorem whole {e : Nat×Nat} (me : e∈graph u) :
    e.1∈reals u w k L ↔ e.2∈reals u w k L := by
  obtain ⟨a,b⟩ := bothEnds me
  rw [mem_reals,mem_reals,and_iff_right a,and_iff_right b,p.real _ me]

include h mk
theorem noReal : w.stalk k∉ends (graph u) := by
  intro m
  have all := h.armed.ready.table.part.subset m
  have sep := (List.nodup_append.mp
    (h.escrow.layout.order.nodup_iff.mp h.armed.ready.table.sparse.1)).2.2
  have dummy : w.stalk k∈ends w.ds := by
    apply ParityTight.ends_iff.mpr
    refine ⟨w.link k,List.mem_map_of_mem mk,?_⟩
    unfold Books.stalk
    split <;> simp
  exact sep _ all _ dummy rfl

theorem realCount (mx : x∈reals u w k L) : x∈L :=
  (List.mem_cons.mp (mem_reals.mp mx).2).resolve_left
    (fun e=>p.noReal h mk (e ▸ (mem_reals.mp mx).1))

include free
theorem nonsplit {e : Nat×Nat} (me : e∈graph u)
    (on : e.1∈reals u w k L) : single s.desk.shelf.B e=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have off := h.ports.unmarked h.escrow.toNetwork (free _ me yes) mk
  exact Bool.false_ne_true (off.symm.trans (p.inner _ (p.realCount h mk on)))

def digits (B L : List Nat) (j : Nat) := if 2*j∈L then coeff B j else 0

include d even
theorem code (mi : i∈L) (mat : Match (w.wires s.desk) (holes L i) m) :
    Enc sc (H w i-Reopen.Gauge.start w k)
      (ParityRoute.code (digits s.desk.shelf.B (reals u w k L)) (List.range (grand u))) := by
  rw [p.realFee h mk d mi mat]
  have nd := (List.nodup_append.mp ((p.paired h mk).nodup_iff.mp p.nd)).1
  apply PortChartClosedPrice.encoded (a:=fun j=>sign s.desk.shelf.B (2*j)) even nd
    (fun _ z=>(mem_reals.mp z).1) (fun _ me=>p.whole me)
  intro j cap hit
  have mm : ParityCode.pair j∈graph u := PortChartClosedPrice.pairOn even cap
  have ff := h.escrow.ff _ mm
  obtain ⟨l,r⟩ := bothEnds mm
  simp only [col,h.bareBit l,h.bareBit r] at ff
  have q : 2*j ∈ s.desk.shelf.B ↔ 2*j+1 ∈ s.desk.shelf.B :=
    notSplit (p.nonsplit h mk free mm hit)
  change (if 2*j∈s.desk.shelf.B then -w.p (2*j) else w.p (2*j))+
    (if 2*j+1∈s.desk.shelf.B then -w.p (2*j+1) else w.p (2*j+1))=tagged sc u (ParityCode.pair j) at ff
  have qr : (tagged sc u (ParityCode.pair j)).aux = tag sc j := by
    simp only [tagged,ParityCode.pair,show 2*j/2=j by omega]
  by_cases yes : 2*j∈s.desk.shelf.B
  · rw [ite_eq_left yes,ite_eq_left (q.mp yes)] at ff
    have e : w.p (2*j)+w.p (2*j+1)= -tagged sc u (ParityCode.pair j) := by grind
    rw [e,sign,ite_eq_left yes]
    change -(tagged sc u (ParityCode.pair j)).aux=_
    rw [qr,tag,Int.mul_neg,Int.mul_one,IntModule.neg_zsmul]
  rw [ite_eq_right yes,ite_eq_right (fun z=>yes (q.mpr z))] at ff
  rw [ff,qr,tag,sign,ite_eq_right yes,Int.mul_one]

#print axioms code
end Slice
end PortChart.Exit
