import BoardPageCanopy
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

open Reopen.Gauge (Pivot)
open Reopen.Gauge.Spine (depths)
open Reopen.Gauge.Heritage (Eligible)
variable {g : ForestLine.Executable.Shelf F}
  (pivot : Pivot g w k r) (pick : ∀ x, Eligible s.desk.shelf w routes k r x→x∈routes k)
  (paid : w.paidAll) (stock : ∀j∈w.cs, Settled sc u s.desk.shelf w routes j)


theorem sumSep {Q : Type} [IntModule Q] {S : Nat→Nat→Bool} {q₀ : Nat→Q}
    {cs : List Nat} (coincide : ∀j∈cs,S j t=true ↔ S j x=true ∧ S j y=true) :
    sep S q₀ cs x y=depth S q₀ cs x+depth S q₀ cs y-(depth S q₀ cs t+depth S q₀ cs t) := by
  induction cs with
  | nil => simp only [sep,depth];grind
  | cons j cs ih =>
    rw [sep,depth,depth,depth,ih (fun _ m=>coincide _ (List.mem_cons_of_mem _ m))]
    have co := coincide _ List.mem_cons_self
    cases a : S j x <;> cases b : S j y <;> cases c : S j t <;>
      simp only [a,b,c,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at co ⊢ <;> grind

include mk cab pivot in
theorem openPrice (d₀ : Docket w) (on : w.sets k x=true) (yes : w.sets k y=true)
    (e : OpenEdge w k x y) (tie : sep w.sets w.q w.cs x y=w.p x+w.p y) :
    H w x+H w y=H w (tip w k)+H w r := by
  have a := (sumSep (q₀:=w.q) (fun j mj=>shared (j:=j) mk d₀ cab on yes e mj)).symm.trans tie
  have b := (d₀.inside mk pivot.inside).symm.trans pivot.tight
  unfold depths at b
  unfold H height
  grind only

def Raw (w : Books P) (routes : Nat→List Nat) (k r x : Nat) :=
  x=tip w k ∨ x∈routes k ∨ x=r

include p h mk cab q both even free occ paid stock
theorem classOf (pick : ∀ x, Eligible s.desk.shelf w routes k r x→x∈routes k)
    (mx : holes L i x) (ext : OpenEdge w k x (m x)) : Raw w routes k r x := by
  by_cases t : x=tip w k
  · exact .inl t
  by_cases eq : x=r
  · exact .inr (.inr eq)
  refine .inr (.inl (pick _ ⟨p.axis mx.1,p.inner _ mx.1,t,eq,?_⟩))
  intro j child on
  have seen₁ := p.descSeen h mk child.key child.below mx.1 on
  exact p.awayVisible h mk cab child.key seen₁ (paid _ child.key) q both
    (stock _ child.key) even free occ ⟨mx,on,ext _ child on⟩

omit even free occ in
theorem stable (mi : i∈L) (N : Match (w.wires s.desk) (holes L i) n)
    (mx : holes L i x) (ext : OpenEdge w k x (m x)) : OpenEdge w k x (n x) := by
  intro j child on
  have seen₁ := p.descSeen h mk child.key child.below mx.1 on
  exact p.sideOf h mk cab child.key seen₁ (paid _ child.key) mi q both
    (stock _ child.key) N mx on (ext _ child on)

#print axioms openPrice
#print axioms classOf
#print axioms stable
end Slice
end PortChart.Exit
