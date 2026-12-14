import BoardPageComplete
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


theorem bond {G : ParityBR.Graph Nat} {A B W : Nat→Prop}
    (dis : ∀i,A i→¬B i) (all : ∀i,W i ↔ A i ∨ B i) (a : Match G A m) (b : Match G B n)
    (sep : ∀c,G.pos c→(∀i,A i→c i→c (m i)) ∨ (∀i,B i→c i→c (n i))) :
    ∃f,Match G W f ∧ (∀i,A i→f i=m i) ∧ (∀i,B i→f i=n i) := by
  classical
  let f := fun i=>if A i then m i else n i
  have ma : ∀i,A i→f i=m i := fun i ai=>ite_eq_left ai
  have nb : ∀i,B i→f i=n i := fun i bi=>ite_eq_right (fun ai=>dis _ ai bi)
  have aa := ParitySplit.congruent a ma
  have bb := ParitySplit.congruent b nb
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩,ma,nb⟩
  · intro i hi
    exact (all _).mpr (((all i).mp hi).imp (aa.maps i) (bb.maps i))
  · intro i hi
    exact ((all i).mp hi).elim (aa.inv i) (bb.inv i)
  · intro i hi
    exact ((all i).mp hi).elim (aa.non i) (bb.non i)
  · intro i hi
    exact ((all i).mp hi).elim (aa.edge i) (bb.edge i)
  intro c hc i j hi hj
  rcases sep c hc with top|bot
  · have one : ∀v,W v ∧ c v ∧ ¬c (f v) → B v ∧ c v ∧ ¬c (f v) := by
      intro v p
      refine ⟨((all v).mp p.1).resolve_left (fun e=>p.2.2 ?_),p.2⟩
      rw [ma _ e]
      exact top _ e p.2.1
    exact bb.tight c hc _ _ (one _ hi) (one _ hj)
  have one : ∀v,W v ∧ c v ∧ ¬c (f v) → A v ∧ c v ∧ ¬c (f v) := by
    intro v p
    refine ⟨((all v).mp p.1).resolve_right (fun e=>p.2.2 ?_),p.2⟩
    rw [nb _ e]
    exact bot _ e p.2.1
  exact aa.tight c hc _ _ (one _ hi) (one _ hj)

theorem interlock {G : ParityBR.Graph Nat} {A B W : Nat→Prop}
    (dis : ∀i,A i→¬B i) (a : Match G A m) (b : Match G B n)
    (ok : Compatible G A B)
    (all : ∀i,W i ↔ (i=x ∨ i=y) ∨ (A i ∨ B i))
    (fresh : ∀ i,i=x∨i=y→¬(A i∨B i)) (ne : x≠y) (xy : G.edge x y) (yx : G.edge y x)
    (special : ∀c,G.pos c→(c x↔c y) ∨
      ((∀i,A i→c i→c (m i)) ∧ (∀i,B i→c i→c (n i)))) :
    ∃f,Match G W f := by
  obtain ⟨f,u,ma,nb⟩ := bond dis (W:=fun i=>A i∨B i) (fun _=>Iff.rfl) a b
    (fun c hc=>(ok c hc).imp (fun p i ai=>p i _ ai (a.maps _ ai))
      (fun p i bi=>p i _ bi (b.maps _ bi)))
  obtain ⟨g,p,_⟩ := ParityConnectPad.pair xy yx ne
  suffices ∀c,G.pos c→(∀i,i=x∨i=y→c i→c (g i)) ∨
      (∀i,A i∨B i→c i→c (f i)) from by
    obtain ⟨t,v,_⟩ := bond fresh all p u this
    exact ⟨t,v⟩
  intro c hc
  rcases special c hc with same|⟨left,right⟩
  · left
    intro i mi ci
    have h := p.maps _ mi
    grind only
  right
  intro i mi ci
  rcases mi with ai|bi
  · rw [ma _ ai];exact left _ ai ci
  rw [nb _ bi];exact right _ bi ci

#print axioms interlock
end Slice
end PortChart.Exit
