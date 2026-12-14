import BoardPageSealed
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


include h mk cab
theorem across (child : Child w j k) (on : w.sets j x=true)
    (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
    (hit : (w.wires s.desk).edge x y)
    (mx : x∈K) (sub : Slice u s w j K) (left : Match M (holes K x) m)
    (my : y∈L) (p : Slice u s w k L) (abs : w.stalk j∉L)
    (right : Match M (holes L y) n) :
    Slice u s w k (w.stalk j::(L++K)) ∧
    ∃f,Match M (holes (w.stalk j::(L++K)) (w.stalk j)) f := by
  have a := p.loose h mk cab child abs
  have off := p.vacated child.key a.miss a.off
  have xy : x≠y := fun e=>Bool.false_ne_true
    (out.2.1.symm.trans ((congrArg (w.sets j) e.symm).trans on))
  have dis (i : Nat) (m : i∈K) (n : i∈L) : False :=
    Bool.false_ne_true ((off _ n).symm.trans (sub.inner _ m))
  have bz : w.stalk j∉K := (List.nodup_cons.mp sub.nd).1
  refine ⟨p.sidePatch h mk cab sub child abs,?_⟩
  apply interlock (fun i a b=>dis i a.1 b.1) left right
    (compatibleSides cab child.key (fun _ a=>sub.inner _ a.1) (fun _ a=>off _ a.1))
    _ _ xy hit (reverseEdge hit)
  · rintro _ ⟨l,ml,paid,rfl⟩
    exact p.isolated h mk cab sub child on out mx my off left right l ml paid
  · intro i
    simp only [holes,List.mem_cons,List.mem_append]
    grind only
  intro i e
  rcases e with rfl|rfl
  · exact fun a=>(dis _ mx (a.resolve_left (fun v=>v.2 rfl)).1)
  exact fun a=>(dis _ (a.resolve_right (fun v=>v.2 rfl)).1 my)

theorem crossing (child : Child w j k) (_pos : 0<w.q j) (on : w.sets j x=true)
    (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
    (hit : (w.wires s.desk).edge x y)
    (xp : Witness u s w j x) (yp : Avoids u s w k j y) :
    Witness u s w k (w.stalk j) := by
  obtain ⟨K,mx,sub,m,left⟩ := xp
  obtain ⟨L,my,p,abs,n,right⟩ := yp
  obtain ⟨slice,proof⟩ := across h mk cab child on out hit mx sub left my p abs right
  exact ⟨_,List.mem_cons_self,slice,proof⟩

#print axioms crossing
end Slice
end PortChart.Exit
