import BoardPageActive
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


def patch (w : Books P) (j : Nat) (L K : List Nat) := L.filter (fun x=>!(w.sets j x)) ++ K

theorem patchMem : x∈patch w j L K ↔ (x∈L ∧ w.sets j x=false) ∨ x∈K := by
  simp [patch]

include p h mk cab mj seen
theorem patchWith : x∈w.stalk k::patch w j L K ↔ (x∈Y ∧ w.sets j x=false) ∨ x∈D := by
  have block := p.seenOff h mk cab mj seen
  have own := (p.selected mj outer).mpr seen
  have off := (h.escrow.stalk mj).2.2
  simp only [List.mem_cons,patchMem] at own ⊢
  grind only

include sub
theorem patchNd : (w.stalk k::patch w j L K).Nodup := by
  have nd := List.nodup_cons.mp p.nd
  have inner := List.nodup_cons.mp sub.nd
  apply List.nodup_cons.mpr
  constructor
  · intro hit
    rcases patchMem.mp hit with a|a
    · exact nd.1 a.1
    exact Bool.false_ne_true ((p.seenOff h mk cab mj seen).symm.trans (sub.inner _ a))
  unfold patch
  exact List.nodup_append.mpr ⟨nd.2.filter _, inner.2,by
    intro x a y b eq
    subst y
    have off : w.sets j x=false := by simpa using (List.mem_filter.mp a).2
    exact Bool.false_ne_true (off.symm.trans (sub.inner _ b))⟩

theorem patchSlots (ml : l∈w.cs) : (w.link l).1∈w.stalk k::patch w j L K ↔
    (w.link l).2∈w.stalk k::patch w j L K := by
  rw [p.patchWith h mk cab mj seen,p.patchWith h mk cab mj seen]
  by_cases eq : j=l
  · subst l
    have yes := (sub.selected mj outer).mp List.mem_cons_self
    exact iff_of_true (.inr yes) (.inr ((sub.saved _ mj).1.mp yes))
  have e : w.sets j (w.link l).1=w.sets j (w.link l).2 :=
    Classical.byContradiction fun ne=>eq ((h.escrow.own _ mj _ ml).mp ne)
  rw [e,(p.saved l ml).1,(sub.saved l ml).1]

theorem patchKeep (ml : l∈w.cs) (mx : x∈w.stalk k::patch w j L K)
    (off : w.sets l (w.stalk k)=false) (on : w.sets l x=true) :
    (w.link l).1∈w.stalk k::patch w j L K := by
  have keep (y : Nat) (my : y∈Y) (outside : w.sets j y=false) (yes : w.sets l y=true) :
      (w.link l).1∈w.stalk k::patch w j L K := by
    apply (p.patchWith h mk cab mj seen).mpr
    refine .inl ⟨(p.saved l ml).2 _ my off yes,Bool.eq_false_iff.mpr fun hit=>?_⟩
    have below := (docket h cab).below ml mj (tipCovers h cab mj ml (.inl rfl) hit)
    exact Bool.false_ne_true (outside.symm.trans (below _ yes))
  rcases (p.patchWith h mk cab mj seen).mp mx with a|a
  · exact keep _ a.1 a.2 on
  cases flag : w.sets l (w.stalk j) with
  | true => exact keep _ ((p.selected mj outer).mpr seen) (h.escrow.stalk mj).2.2 flag
  | false => exact (p.patchWith h mk cab mj seen).mpr (.inr ((sub.saved _ ml).2 _ a flag on))

theorem patchSlice : Slice u s w k (patch w j L K) := by
  refine ⟨p.patchNd h mk cab mj seen sub,?_,?_,?_,fun l ml=>
    ⟨p.patchSlots h mk cab mj seen sub ml,fun _ a off on=>
      p.patchKeep h mk cab mj seen sub ml a off on⟩⟩
  · intro x mx
    exact (patchMem.mp mx).elim (fun a=>p.axis a.1) (fun a=>sub.axis a)
  · intro x mx
    exact (patchMem.mp mx).elim (fun a=>p.inner _ a.1)
      (fun a=>p.seenBelow h mk cab mj seen _ (sub.inner _ a))
  intro e me
  rw [p.patchWith h mk cab mj seen,p.patchWith h mk cab mj seen,p.real _ me,sub.real _ me,
    h.escrow.real _ mj _ me]

#print axioms patchSlice
end Slice
end PortChart.Exit
