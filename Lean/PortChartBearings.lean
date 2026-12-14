import PortChartRenewal
import PortChartRing
import PortChartPhysicalFace

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


theorem depthRead (v : ∀j∈w.cs,w.sets j x=w.sets j y) :
    depths w x=depths w y := by
  suffices ∀ l,l⊆w.cs → depth w.sets w.q l x=depth w.sets w.q l y from this _ (fun _ m=>m)
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    intro sub
    rw [depth,depth,v _ (sub List.mem_cons_self),ih (fun _ p=>sub (List.mem_cons_of_mem _ p))]

theorem Docket.childDepth (a : Docket w) (m : k∈w.cs) (j : Child w i k) :
    ancestorPay w i=depths w (tip w k) := by
  apply depthRead
  intro l n
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    have ne : l≠i := by
      rintro rfl
      exact Bool.false_ne_true ((a.both n).2.1.symm.trans yes)
    have tipon : w.sets l (tip w i)=true := by
      apply Classical.byContradiction
      intro miss
      exact ne ((a.door j.key n).mp (fun eq=>miss (eq.symm.trans yes)))
    have inner := a.below j.key n tipon
    rcases a.shape.lam _ m _ n with h|h|no
    · exact h _ (a.both m).1
    · have eq := (j.direct l n inner h).resolve_left ne
      subst l
      exact (a.both m).1
    exact False.elim (Bool.false_ne_true ((no _ (j.below _ (a.both j.key).1)).symm.trans tipon))
  intro yes
  have eq : w.sets k (bud w i)=w.sets k (tip w i) :=
    Classical.byContradiction (fun ne=>j.ne ((a.door j.key m).mp ne).symm)
  exact a.below m n yes _ (eq.trans (j.below _ (a.both j.key).1))

theorem Docket.flatDepth [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] (a : Docket w) (m : k∈w.cs) (inside : w.sets k x=true)
    (no : ∀j,Child w j k → w.sets j x=false) :
    depths w x=depths w (tip w k) := by
  apply depthRead
  intro l n
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    rcases a.shape.lam _ m _ n with h|h|off
    · exact h _ (a.both m).1
    · by_cases eq : l=k
      · exact eq ▸ (a.both m).1
      obtain ⟨z,live,sub⟩ := Child.enclosing a.shape n eq h
      exact False.elim (Bool.false_ne_true ((no z live).symm.trans (sub _ yes)))
    exact False.elim (Bool.false_ne_true ((off _ inside).symm.trans yes))
  intro yes
  exact a.below m n yes _ inside

def Ground (u : Input F P) (w : Books P) (k i : Nat) :=
  2*i∈ends (graph u) ∧ w.sets k (2*i)=true

def Plain (u : Input F P) (w : Books P) (k i : Nat) :=
  Ground u w k i ∧ ∀ j,Child w j k → w.sets j (2*i)=false

def point (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

/-- Physical dispatch: parity of the address distinguishes a singleton
ground pair from a named direct child. The orientation of the singleton
is stored, because an exchange reverses both labels of the pair. -/
structure Disc where
  wheel : Wheel
  parity : Nat→Bool

variable {z : Disc}

def Disc.at (z : Disc) (u : Input F P) (w : Books P) (k i j : Nat) (b : Bool) :=
  Face u w k i j (if j%2=0 then if b then z.parity (j/2) else !(z.parity (j/2)) else b)

variable [LE P] {sc : Scalars P}

def Charge (u : Input F P) (w : Books P) (k : Nat) (z : Disc) (sc : Scalars P)
    (j g : Nat) :=
  Enc sc (-w.p g-w.p (tip w k)) (ParityRoute.code (z.wheel.side j true) (List.range (grand u)))

structure Bearings (sc : Scalars P) (u : Input F P) (B : List Nat) (w : Books P)
    (k : Nat) (z : Disc) : Prop where
  chart : z.wheel.Chart (List.range (grand u)) (coeff B) (Ground u w k)
  total : Enc sc (-(w.p (tip w k)+w.p (tip w k))) (ParityRoute.code z.wheel.total (List.range (grand u)))
  marked : ∀ j,Child w j k →
    z.wheel.use (2*j+1) ∧ (∀i,z.wheel.Slot (Ground u w k) (2*j+1) i ↔ Ground u w j i) ∧
    Charge u w k z sc (2*j+1) (bud w j)
  plain : ∀ l,Plain u w k l →
    z.wheel.use (2*l) ∧ (∀i,z.wheel.Slot (Ground u w k) (2*l) i ↔ i=l) ∧
    Charge u w k z sc (2*l) (point l (!z.parity l))

def Admits (sc : Scalars P) (u : Input F P) (B : List Nat) (w : Books P)
    (k : Nat) (z : Disc) (x : Nat) :=
  z.wheel.Certified (List.range (grand u)) (coeff B) (Ground u w k) sc (H w x-start w k)

#print axioms depthRead
#print axioms Docket.childDepth
#print axioms Docket.flatDepth
end PortChart.Exit.Reopen.Gauge
