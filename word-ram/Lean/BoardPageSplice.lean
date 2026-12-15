import BoardPagePatch
import ParitySplit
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


include cab mj
theorem compatibleSides {I O : Nat→Prop} (inside : ∀x, I x→w.sets j x=true)
    (outside : ∀x,O x→w.sets j x=false) : Compatible (w.wires s.desk) I O := by
  rintro _ ⟨l,ml,_,rfl⟩
  rcases cab.top.lam j mj l ml with jl|lj|no
  · exact .inl (fun _ y _ my _=>jl _ (inside y my))
  · exact .inr (fun x _ mx _ on=>False.elim
      (Bool.false_ne_true ((outside x mx).symm.trans (lj _ on))))
  exact .inl (fun x _ mx _ on=>False.elim
    (Bool.false_ne_true ((no _ (inside x mx)).symm.trans on)))

include p h mk seen pos mi q
theorem outOnly (on : w.sets j i=true) :
    Match M (fun x=>x∈L ∧ w.sets j x=false) m := by
  have lifted (x : Nat) (mx : x∈L ∧ w.sets j x=false) : holes L i x :=
    ⟨mx.1,fun e=>Bool.false_ne_true (mx.2.symm.trans (e.symm ▸ on))⟩
  apply restrict q lifted
  intro x mx
  have a := lifted _ mx
  have b := q.maps _ a
  refine ⟨b.1,Bool.eq_false_iff.mpr fun inside=>?_⟩
  have closed := (p.selfReduced h mk cab mj seen pos q on mi).maps _
    ⟨List.mem_filter.mpr ⟨b.1,inside⟩,b.2⟩
  rw [q.inv _ a] at closed
  exact Bool.false_ne_true (mx.2.symm.trans (List.mem_filter.mp closed.1).2)

include sub
theorem patchMatch (on : w.sets j i=true) (my : y∈K)
    (inner : Match M (holes K y) n) :
    Match M (holes (patch w j L K) y) (fun x=>if w.sets j x then n x else m x) := by
  let O := fun x=>x∈L ∧ w.sets j x=false
  have part := p.outOnly h mk cab mj seen pos mi q on
  have inJ : ∀x,holes K y x→w.sets j x=true := fun _ a=>sub.inner _ a.1
  refine ParitySplit.glued (I:=holes K y) (O:=O) ?_
    (ParitySplit.congruent inner (fun _ a=>ite_eq_left (inJ _ a)))
    (ParitySplit.congruent part (fun _ a=>ite_eq_right (by rw [a.2]; decide)))
    (compatibleSides cab mj inJ (fun _ a=>a.2))
  intro x
  have yes := sub.inner _ my
  simp only [holes,patchMem,O]
  grind only

omit p seen mi q sub in
theorem splice (below : Below w.sets j k) (on : w.sets j i=true)
    (path : Witness u s w k i) (page : Witness u s w j y) : Witness u s w k y := by
  obtain ⟨L,mi,p,m,q⟩ := path
  obtain ⟨K,my,sub,n,N⟩ := page
  have seen := p.descSeen h mk mj below mi on
  exact ⟨_,patchMem.mpr (.inr my),p.patchSlice h mk cab mj seen sub,_,
    p.patchMatch h mk cab mj seen pos mi q sub on my N⟩

#print axioms splice
end Slice
end PortChart.Exit
