import BoardPageCover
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


include p h mk
theorem descSeen (mj : j∈w.cs) (lo : Below w.sets j k) (mx : x∈L)
    (on : w.sets j x=true) : (w.link j).1∈Y :=
  (p.saved _ mj).2 _ (List.mem_cons_of_mem _ mx)
    (Bool.eq_false_iff.mpr fun e=>Bool.false_ne_true
      ((h.escrow.stalk mk).2.2.symm.trans (lo _ e))) on

include cab mj seen pos q both live even free occ
theorem awayVisible (a : AwayAt w L i j m x) : x∈routes j := by
  have sub := p.subSlice h mk cab mj seen
  have small := p.awayReduced h mk cab mj seen pos q a
  have neq := sub.notOwnTip h mj (docket h cab)
    (List.mem_filter.mpr ⟨a.1.1,a.2.1⟩) small even free (p.occSub h mk occ cab mj seen)
  exact (outsideClass mj live both a.2.1 a.2.2 (q.edge _ a.1).1).resolve_left neq

include mi N
theorem internal (children : ∀y∈routes j, HasPage u s w j y)
    (keep : w.sets j i=true → HasPage u s w j i)
    (mx : holes L i x) (on : w.sets j x=true) (inside : w.sets j (m x)=true) :
    m x=n x := by
  have sub := p.subSlice h mk cab mj seen
  have occupied := p.occSub h mk occ cab mj seen
  have loc := List.mem_filter.mpr (show x∈L ∧ w.sets j x=true from ⟨mx.1,on⟩)
  cases e : w.sets j i with
  | true =>
    exact sub.matchedKnown h mj (docket h cab) (List.mem_filter.mpr ⟨mi,e⟩)
      (p.selfReduced h mk cab mj seen pos q e mi) even free occupied
      (p.selfReduced h mk cab mj seen pos N e mi) (keep e) ⟨loc,mx.2⟩
  | false =>
    obtain ⟨y,a⟩ := p.awayExists h mk cab mj seen q e
    obtain ⟨z₁,b⟩ := p.awayExists h mk cab mj seen N e
    have eq := p.pin h mk cab mj seen pos q both live N a b
    subst z₁
    have hit := p.awayVisible h mk cab mj seen pos q both live even free occ a
    have xy : x≠y := by
      intro same
      subst y
      exact Bool.false_ne_true (a.2.2.symm.trans inside)
    exact sub.matchedKnown h mj (docket h cab) (List.mem_filter.mpr ⟨a.1.1,a.2.1⟩)
      (p.awayReduced h mk cab mj seen pos q a) even free occupied
      (p.awayReduced h mk cab mj seen pos N b) (children _ hit) ⟨loc,xy⟩

#print axioms internal
end Slice
end PortChart.Exit
