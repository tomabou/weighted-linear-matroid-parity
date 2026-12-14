import BoardPageBoundary
/-! Two matching terms on the same paired support necessarily take
the same interior exit at every visited positive child. -/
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

open PortController (grand)
include live

theorem separate (hi : x∈routes j) (hj : y∈routes j) (eq : H w x=H w y) : x=y := by
  obtain ⟨n,t,_,price⟩ := live.1.node
  have li := (t _).mpr hi
  have lj := (t _).mpr hj
  have fi := n.good _ li
  have fj := n.good _ lj
  have e : ParityRoute.code (n.tag x) (List.range (grand u))=
      ParityRoute.code (n.tag y) (List.range (grand u)) := by
    apply ParityPriceDigits.inject sc
    rw [←price _ li,←price _ lj,eq]
  apply n.sep x y li lj
  intro l
  by_cases b : l∈List.range (grand u)
  · have := ParityRoute.recover fi.small fj.small fi.small fi.small _ (by rw [e]) l b
    omega
  have zi : n.tag x l=0 := Classical.byContradiction (fun ne=>b (fi.used l ne).2.1)
  have zj : n.tag y l=0 := Classical.byContradiction (fun ne=>b (fj.used l ne).2.1)
  exact zi.trans zj.symm

include d mj
theorem notTip (hi : x∈routes j) : H w x ≠ H w (tip w j) := by
  obtain ⟨n,t,norm,price⟩ := live.1.node
  have here := (t _).mpr hi
  have nz := PortChartRebase.nonzero (norm _ here) (price _ here)
  rw [d.fromTip mj]
  intro eq
  apply nz
  change (H w x).aux-(Reopen.Gauge.start w j).aux=0
  rw [eq]
  grind

theorem byHeight (a : x=tip w j ∨ x∈routes j) (b : y=tip w j ∨ y∈routes j)
    (eq : H w x=H w y) : x=y := by
  rcases a with rfl|a <;> rcases b with rfl|b
  · rfl
  · exact False.elim (notTip d mj live b eq.symm)
  · exact False.elim (notTip d mj live a eq)
  exact separate live a b eq

omit d in
theorem outsideClass (both : Double s.desk.shelf w) (on : w.sets j x=true)
    (off : w.sets j y=false) (hit : Touch s.desk.shelf.M x y) :
    x=tip w j ∨ x∈routes j := by
  by_cases e : y=w.stalk j
  · subst y
    exact .inl (both _ mj x on hit.symm)
  right
  apply live.2 x on
  exact ⟨y,by simp [cabin,off,show y≠Reopen.bud w j from e],hit⟩

omit d
include h mk cab p seen pos q both
theorem pin (N : Match (w.wires s.desk) (holes L i) n)
    (a : AwayAt w L i j m x) (b : AwayAt w L i j n y) : x=y := by
  have d₀ := docket h cab
  have ax := outsideClass mj live both a.2.1 a.2.2 (q.edge _ a.1).1
  have by₁ := outsideClass mj live both b.2.1 b.2.2 (N.edge _ b.1).1
  apply byHeight d₀ mj live ax by₁
  exact (p.subSlice h mk cab mj seen).sameHeight h mj d₀
    (List.mem_filter.mpr ⟨a.1.1,a.2.1⟩) (List.mem_filter.mpr ⟨b.1.1,b.2.1⟩)
    (p.awayReduced h mk cab mj seen pos q a) (p.awayReduced h mk cab mj seen pos N b)

include mi
theorem sideOf (N : Match (w.wires s.desk) (holes L i) n) (mx : holes L i x)
    (on : w.sets j x=true) (out : w.sets j (m x)=false) : w.sets j (n x)=false := by
  have a : AwayAt w L i j m x := ⟨mx,on,out⟩
  cases e : w.sets j i with
  | true => exact False.elim (p.noSelfAway h mk cab mj seen pos mi q e a)
  | false =>
    obtain ⟨y,b⟩ := p.awayExists h mk cab mj seen N e
    rw [p.pin h mk cab mj seen pos q both live N a b]
    exact b.2.2

#print axioms pin
#print axioms sideOf
end Slice
end PortChart.Exit
