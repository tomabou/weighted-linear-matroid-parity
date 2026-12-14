import BoardPageVent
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



variable {v : Nat} (even : u.m%2=0) (free : Free u s.desk s.mark)
  (c : Child w j k)

include p h mk cab q both even free c
theorem realLead (positive : 0<w.q j) (off : w.sets j i=false)
    (mv : v∈L) (real : v∈ends (graph u)) (on : w.sets j v=true) :
    Lead s w k j := by
  have seen₁ := p.descSeen h mk c.key c.below mv on
  obtain ⟨x,a⟩ := p.awayExists h mk cab c.key seen₁ q off
  have edge := q.edge x a.1
  refine ⟨x,m x,a.2.1,a.2.2,?_,p.inner _ (q.maps _ a.1).1,edge⟩
  intro eq
  have touch : Touch s.desk.shelf.M (w.stalk j) x := by rw [←eq];exact edge.1.symm
  have old : x=tip w j := both _ c.key x a.2.1 touch
  have sub := p.subSlice h mk cab c.key seen₁
  have mat := p.awayReduced h mk cab c.key seen₁ positive q a
  have e := sub.realPerm h c.key (docket h cab) even free
    (List.mem_filter.mpr ⟨a.1.1,a.2.1⟩) mat
  have yes : v∈reals u w j (L.filter (w.sets j)) :=
    mem_reals.mpr ⟨real,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mv,on⟩)⟩
  have my := e.mem_iff.mp yes
  unfold readReal at my
  dsimp only at my
  have zero : (Reopen.Gauge.start w j-Reopen.Gauge.start w j +
      (Reopen.Gauge.start w j-Reopen.Gauge.start w j)).aux=(0:P) := by
    change ((Reopen.Gauge.start w j).aux-(Reopen.Gauge.start w j).aux)+
      ((Reopen.Gauge.start w j).aux-(Reopen.Gauge.start w j).aux)=0
    grind
  rw [old,(docket h cab).fromTip c.key,zero,readZero] at my
  exact List.not_mem_nil my

omit p q both even free in
theorem budLead (path : Witness u s w k (w.stalk j)) : Lead s w k j := by
  obtain ⟨L,mb,p,m,q⟩ := path
  have seen₁ := (p.selected c.key outer).mp (List.mem_cons_of_mem _ mb)
  obtain ⟨x,a⟩ := p.awayExists h mk cab c.key seen₁ q (h.escrow.stalk c.key).2.2
  exact ⟨x,m x,a.2.1,a.2.2,(q.maps _ a.1).2,p.inner _ (q.maps _ a.1).1,q.edge _ a.1⟩

#print axioms realLead


#print axioms budLead
end Slice
end PortChart.Exit
