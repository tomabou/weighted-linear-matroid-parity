import BoardPageSplice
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


theorem otherUnique {G : ParityBR.Graph Nat} {I O W : Nat→Prop}
    (dis : ∀x,I x→¬O x) (all : ∀x,W x↔I x∨O x) (ok : Compatible G I O)
    (part : ∀m,Match G W m→Match G I m ∧ Match G O m)
    (only : Unique G W) : Unique G O := by
  classical
  obtain ⟨m,q,one⟩ := only
  obtain ⟨cut,out⟩ := part _ q
  refine ⟨m,out,?_⟩
  intro n t x mx
  let f := fun y=>if I y then m y else n y
  have a : ∀ y,I y→f y=m y := fun _ yes=>ite_eq_left yes
  have b : ∀ y,O y→f y=n y := fun y yes=>ite_eq_right (fun e=>dis y e yes)
  have joint : Match G W f :=
    ParitySplit.glued all (ParitySplit.congruent cut a) (ParitySplit.congruent t b) ok
  exact (b _ mx).symm.trans (one f joint x ((all x).mpr (.inr mx)))

def outside (w : Books P) (j : Nat) (L : List Nat) := fun x=>x∈L ∧ w.sets j x=false

include p h mk cab mj seen pos mi
theorem outsideUnique (on : w.sets j i=true) (only : Unique M (holes L i)) :
    Unique M (outside w j L) := by
  let I := holes (L.filter (w.sets j)) i
  have inner : ∀ x,I x→w.sets j x=true := fun _ a=>(List.mem_filter.mp a.1).2
  refine otherUnique (I:=I) (fun x a b=>Bool.false_ne_true (b.2.symm.trans (inner x a)))
    ?_ (compatibleSides cab mj inner (fun _ a=>a.2))
    (fun _ q=>⟨p.selfReduced h mk cab mj seen pos q on mi,
      p.outOnly h mk cab mj seen pos mi q on⟩) only
  intro x
  simp only [holes,I,outside,List.mem_filter]
  cases flag : w.sets j x <;> grind only

include sub
theorem smallPatch : (patch w j L K).filter (w.sets j)=K := by
  have a : (L.filter (fun x=>!(w.sets j x))).filter (w.sets j)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mx
    simpa using (List.mem_filter.mp mx).2
  have b : K.filter (w.sets j)=K := List.filter_eq_self.mpr sub.inner
  rw [patch,List.filter_append,a,b,List.nil_append]

theorem patchUnique (on : w.sets j i=true) (only : Unique M (holes L i))
    (my : y∈K) (inside : Unique M (holes K y)) : Unique M (holes (patch w j L K) y) := by
  have cut := p.patchSlice h mk cab mj seen sub
  have lite := p.smallPatch h mk cab mj seen pos mi sub
  have ky := sub.inner y my
  have inner : ∀ x,holes K y x→w.sets j x=true := fun _ a=>sub.inner _ a.1
  have root : y∈patch w j L K := patchMem.mpr (.inr my)
  have here := cut.descSeen h mk mj (p.seenBelow h mk cab mj seen) root ky
  refine ParityBR.combine (fun x a b=>Bool.false_ne_true (b.2.symm.trans (inner x a)))
    ?_ (compatibleSides cab mj inner (fun _ a=>a.2)) ?_ inside
    (p.outsideUnique h mk cab mj seen pos mi on only)
  · intro x
    simp only [holes,patchMem,outside]
    grind only
  intro m q
  have l := cut.selfReduced h mk cab mj here pos q ky root
  rw [lite] at l
  have r := cut.outOnly h mk cab mj here pos root q ky
  have eq : (fun x=>x∈patch w j L K ∧ w.sets j x=false)=outside w j L := by
    funext x
    simp only [patchMem,outside]
    have hit := sub.inner x
    grind only
  rw [eq] at r
  exact ⟨l,r⟩

#print axioms patchUnique
end Slice
end PortChart.Exit
