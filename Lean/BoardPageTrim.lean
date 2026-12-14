import BoardPagePeel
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


def Untipped (w : Books P) (i : Nat) := ∀ j∈w.cs,i≠tip w j

def Witness (u : Input F P) (s : Frontline F P) (w : Books P) (k i : Nat) :=
  ∃L,i∈L ∧ Slice u s w k L ∧ ∃m, Match (w.wires s.desk) (holes L i) m

def Clean (u : Input F P) (s : Frontline F P) (w : Books P) (k i : Nat) :=
  ∃L,i∈L ∧ Slice u s w k L ∧ Occupies u w (w.stalk k::L) ∧
    ∃m, Match (w.wires s.desk) (holes L i) m

include h cab mk
theorem trim (nt : Untipped w i) (wt : Witness u s w k i) : Clean u s w k i := by
  obtain ⟨W,u₁,u₂,m,q⟩ := wt
  suffices ∀ n : Nat, ∀ L : List Nat, L.length<n → i∈L → Slice u s w k L →
      Match (w.wires s.desk) (holes L i) m → Clean u s w k i from
    this _ W (Nat.lt_succ_self _) u₁ u₂ q
  intro n
  induction n with
  | zero => intro L len; omega
  | succ n ih =>
    intro L len mi p q
    cases flag : w.cs.reverse.find? (wasted u w k L) with
    | none => exact ⟨L,mi,p,p.paidReal h mk cab flag,m,q⟩
    | some j =>
      obtain ⟨mj,seen,sole⟩ := p.lastPair h cab flag
      have mt : holes L i (tip w j) := ⟨(List.mem_filter.mp
        ((p.subSlice h mk cab mj seen).ownTip mj (docket h cab))).1,(nt j mj).symm⟩
      have diff : j≠k := by
        intro eq
        subst j
        exact nt k mk (sole _ mi (p.inner _ mi))
      have mb := q.maps _ mt
      have bt : m (tip w j)=w.stalk j :=
        gateOnly h cab mj (Bool.eq_false_iff.mpr fun on=>q.non _ mt
          ((sole _ mb.1 on).symm)) (q.edge _ mt).1
      rw [bt] at mb
      have tb := q.inv _ mt
      rw [bt] at tb
      have lt := p.smaller h mk mj seen diff
      refine ih (L.filter (retained w j)) (by omega) (remain.mpr ⟨mi,fun a=>?_⟩)
        (p.deplete h mk mj diff sole) ?_
      · exact ((marks.mp a).elim mb.2.symm (nt _ mj))
      apply restrict q (fun _ mx=>⟨(remain.mp mx.1).1,mx.2⟩)
      intro x mx
      have hx : holes L i x := ⟨(remain.mp mx.1).1,mx.2⟩
      refine ⟨remain.mpr ⟨(q.maps _ hx).1,fun a=>?_⟩,(q.maps _ hx).2⟩
      apply (remain.mp mx.1).2
      apply marks.mpr
      rw [←q.inv x hx]
      rcases marks.mp a with b|t
      · exact .inr ((congrArg m b).trans tb)
      · exact .inl ((congrArg m t).trans bt)

#print axioms trim
end Slice
end PortChart.Exit
