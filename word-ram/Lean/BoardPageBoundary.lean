import BoardPageCut
/-! Every positive visited interior is odd. Restriction to it either
keeps the deleted site or deletes its only exterior endpoint. -/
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

def AwayAt (w : Books P) (L : List Nat) (i j : Nat) (m : Nat→Nat) (x : Nat) :=
  holes L i x ∧ w.sets j x=true ∧ w.sets j (m x)=false

include p h mk cab mj seen
theorem cutSize : (L.filter (w.sets j)).length%2=1 := by
  have old := p.subSlice h mk cab mj seen
  have z := old.ownTip mj (docket h cab)
  have entry := List.mem_filter.mp z
  rw [←popLength]
  exact p.odd h mk (docket h cab) mj entry.1 entry.2

omit p h mk cab seen in
theorem cutQuota (pos : 0<w.q j) :
    OneCut (w.wires s.desk) L (L.filter (w.sets j)) := by
  right
  exact ⟨fun x=>w.sets j x=true,⟨j,mj,pos,rfl⟩,fun i m=>by simp [m]⟩

omit p h mk cab mj seen in
theorem onlyLoss : Allowed (w.wires s.desk) (fun x=>x=i) :=
  fun _ _ _ _ a b=>a.2.trans b.2.symm

include pos q
theorem selfReduced (on : w.sets j i=true) (mi : i∈L) :
    Match (M) (holes (L.filter (w.sets j)) i) m :=
  ParityBR.strip (Z:=fun x=>x=i) q List.filter_sublist.subset (cutQuota mj pos)
    onlyLoss ((List.nodup_cons.mp p.nd).2.filter _) (p.cutSize h mk cab mj seen)
    (.inr ⟨List.mem_filter.mpr ⟨mi,on⟩,rfl⟩)

theorem awayReduced (out : AwayAt w L i j m x) :
    Match (M) (holes (L.filter (w.sets j)) x) m :=
  ParityBR.strip (Z:=fun y=>y=i) q List.filter_sublist.subset (cutQuota mj pos)
    onlyLoss ((List.nodup_cons.mp p.nd).2.filter _) (p.cutSize h mk cab mj seen)
    (.inl ⟨List.mem_filter.mpr ⟨out.1.1,out.2.1⟩,out.1.2,
      fun e=>Bool.false_ne_true (out.2.2.symm.trans (List.mem_filter.mp e).2)⟩)

omit pos in
theorem awayExists (off : w.sets j i=false) : ∃x,AwayAt w L i j m x := by
  apply Classical.byContradiction
  intro no
  have sub : ∀x∈R,holes L i x := by
    intro x mx
    have z := List.mem_filter.mp mx
    exact ⟨z.1,fun e=>Bool.false_ne_true (off.symm.trans (e ▸ z.2))⟩
  have closed : ∀x∈R,m x∈R := by
    intro x mx
    have a := sub _ mx
    refine List.mem_filter.mpr ⟨(q.maps _ a).1,?_⟩
    cases d : w.sets j (m x) with
    | false => exact False.elim (no ⟨x,a,(List.mem_filter.mp mx).2,d⟩)
    | true => rfl
  have sz := ParityBR.even q ((List.nodup_cons.mp p.nd).2.filter _) sub closed
  exact Nat.zero_ne_one (sz.symm.trans (p.cutSize h mk cab mj seen))

include mi in
theorem noSelfAway (on : w.sets j i=true) (out : AwayAt w L i j m x) : False := by
  have r := p.selfReduced h mk cab mj seen pos q on mi
  have eq := r.maps _ ⟨List.mem_filter.mpr ⟨out.1.1,out.2.1⟩,out.1.2⟩
  exact Bool.false_ne_true (out.2.2.symm.trans (List.mem_filter.mp eq.1).2)

#print axioms selfReduced
#print axioms awayReduced
#print axioms awayExists
end Slice
end PortChart.Exit
