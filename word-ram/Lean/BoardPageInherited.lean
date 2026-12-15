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

open Reopen.Gauge (Pivot)
open Reopen.Gauge.Spine (depths)
open Reopen.Gauge.Heritage (Eligible)
variable {g : ForestLine.Executable.Shelf F}
  (pivot : Pivot g w k r) (pick : ∀ x, Eligible s.desk.shelf w routes k r x→x∈routes k)
  (paid : w.paidAll) (stock : ∀j∈w.cs, Settled sc u s.desk.shelf w routes j)

variable (kid : ∀j,Child w j k→∀x∈routes j, HasPage u s w j x)
  (keep : ∀j,Child w j k→w.sets j i=true→HasPage u s w j i)


def RealPages (u : Input F P) (s : Frontline F P) (w : Books P) (k : Nat) :=
  ∀ i∈ends (graph u),w.sets k i=true→ HasPage u s w k i

def RealPaths (u : Input F P) (s : Frontline F P) (w : Books P) (k : Nat) :=
  ∀ i∈ends (graph u),w.sets k i=true→ Witness u s w k i

def ChildPaths (u : Input F P) (s : Frontline F P) (w : Books P) (routes : Nat→List Nat) (k : Nat) :=
  ∀ j,Child w j k→w.stalk j∈routes k→Witness u s w k (w.stalk j)

theorem HasPage.witness (a : HasPage u s w k i) : Witness u s w k i := by
  obtain ⟨L,mi,p,_,m,q,_⟩ := a
  exact ⟨L,mi,p,m,q⟩

include h mk
theorem represented (a : HasPage u s w k i) : ∃x∈ends (graph u),w.sets k x=true := by
  obtain ⟨L,_,p,occ,_⟩ := a
  obtain ⟨x,mx,real,_⟩ := occ _ List.mem_cons_self
  exact ⟨x,real,p.inner _ (p.realCount h mk (mem_reals.mpr ⟨real,mx⟩))⟩

include cab paid stock kid
theorem lifted (all : RealPaths u s w k) (c : Child w j k) (hit : i∈routes j) :
    Witness u s w k i := by
  have a := kid j c _ hit
  obtain ⟨x,real,on⟩ := represented h c.key a
  exact splice h mk cab c.key (paid _ c.key) c.below on (all x real (c.below _ on)) a.witness

theorem place (e : Eligible s.desk.shelf w routes k r i) (mi : i∈routes k)
    (all : RealPaths u s w k) (children : ChildPaths u s w routes k) : Witness u s w k i := by
  by_cases below : ∃j,Child w j k ∧ w.sets j i=true
  · obtain ⟨j,c,on⟩ := below
    exact lifted h mk cab paid stock kid all c (e.2.2.2.2 _ c on)
  rcases physical h e.1 with real|disk
  · exact all _ real e.2.1
  obtain ⟨j,mj,slot⟩ := named h disk
  have nest := (docket h cab).below mj mk (tipCovers h cab mk mj slot e.2.1)
  have neq : j≠k := by
    rintro rfl
    rcases marks.mp slot with rfl|eq
    · exact Bool.false_ne_true ((h.escrow.stalk mj).2.2.symm.trans e.2.1)
    exact e.2.2.1 eq
  obtain ⟨l,c,lo⟩ := canopy mk (docket h cab) cab mj nest neq
  have off : w.sets l i=false := Bool.eq_false_iff.mpr (fun on=>below ⟨l,c,on⟩)
  rcases marks.mp slot with rfl|rfl
  · by_cases eq : j=l
    · subst l;exact children _ c mi
    have on := (shell h cab).inside mj c.key eq lo (cabin_iff.mpr (.inr rfl))
    exact False.elim (Bool.false_ne_true (off.symm.trans on))
  exact False.elim (Bool.false_ne_true (off.symm.trans (lo _ ((docket h cab).both mj).1)))

#print axioms place
end Slice
end PortChart.Exit
