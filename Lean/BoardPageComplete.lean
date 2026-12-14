import BoardPageFactor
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


include h mk cab mj
theorem patchCovered (p : Slice u s w k L) (seen : (w.link j).1∈Y)
    (sub : Slice u s w j K)
    (outside : Occupies u w (w.stalk k::L)) (inside : Occupies u w (w.stalk j::K)) :
    Occupies u w (w.stalk k::patch w j L K) := by
  intro x mx
  rcases (p.patchWith h mk cab mj seen).mp mx with a|a
  · obtain ⟨y,my,real,cover⟩ := outside _ a.1
    cases hit : w.sets j y with
    | false => exact ⟨y,(p.patchWith h mk cab mj seen).mpr (.inl ⟨my,hit⟩),real,cover⟩
    | true =>
      obtain ⟨z,mz,real,_⟩ := inside _ List.mem_cons_self
      have atJ := sub.inner _ (sub.realCount h mj (mem_reals.mpr ⟨real,mz⟩))
      refine ⟨z,(p.patchWith h mk cab mj seen).mpr (.inr mz),real,?_⟩
      intro l ml on
      rcases cab.top.lam j mj l ml with jl|lj|no
      · exact jl _ atJ
      · exact False.elim (Bool.false_ne_true (a.2.symm.trans (lj _ on)))
      exact False.elim (Bool.false_ne_true ((no _ hit).symm.trans (cover _ ml on)))
  obtain ⟨y,my,real,cover⟩ := inside _ a
  exact ⟨y,(p.patchWith h mk cab mj seen).mpr (.inr my),real,cover⟩

include pos
theorem complete (below : Below w.sets j k) (on : w.sets j i=true)
    (path : HasPage u s w k i) (page : HasPage u s w j y) : HasPage u s w k y := by
  obtain ⟨L,mi,p,occ,m⟩ := path
  obtain ⟨K,my,sub,inJ,n⟩ := page
  have seen := p.descSeen h mk mj below mi on
  exact ⟨_,patchMem.mpr (.inr my),p.patchSlice h mk cab mj seen sub,
    patchCovered h mk cab mj p seen sub occ inJ,
    p.patchUnique h mk cab mj seen pos mi sub on m my n⟩

#print axioms complete
end Slice
end PortChart.Exit
