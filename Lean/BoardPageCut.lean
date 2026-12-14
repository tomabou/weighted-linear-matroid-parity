import BoardPagePad
/-! Restrict a paired word to an arbitrary visited (not necessarily
direct) descendant. Membership is relative to that descendant's own
stalk. -/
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


include p h mk cab mj seen
theorem seenBelow : Below w.sets j k := by
  by_cases eq : j=k
  · exact eq ▸ (fun _ h=>h)
  have t := (p.selected mj innerTip).mpr seen
  have ne : tip w j≠w.stalk k := by
    intro e
    exact eq (oneMark h mj mk innerTip (e.symm ▸ outer))
  exact (docket h cab).below mj mk (p.inner _ ((List.mem_cons.mp t).resolve_left ne))

theorem seenOff : w.sets j (w.stalk k)=false := by
  have sub := p.seenBelow h mk cab mj seen
  exact Bool.eq_false_iff.mpr (fun e=>Bool.false_ne_true
    ((h.escrow.stalk mk).2.2.symm.trans (sub _ e)))

theorem insideMem :
    x∈w.stalk j::L.filter (w.sets j) ↔
      x∈w.stalk k::L ∧ (x=w.stalk j ∨ w.sets j x=true) := by
  have b := (p.selected mj outer).mpr seen
  have off := p.seenOff h mk cab mj seen
  simp only [List.mem_cons,List.mem_filter] at b ⊢
  grind

theorem subSlice : Slice u s w j (L.filter (w.sets j)) := by
  have partial0 : (R)⊆L := List.filter_sublist.subset
  refine ⟨?_,fun _ a=>p.axis (partial0 a),fun _ a=>(List.mem_filter.mp a).2,?_,?_⟩
  · refine List.nodup_cons.mpr ⟨?_,(List.nodup_cons.mp p.nd).2.filter _⟩
    intro yes
    exact Bool.false_ne_true ((h.escrow.stalk mj).2.2.symm.trans (List.mem_filter.mp yes).2)
  · intro e me
    have a : e.1≠w.stalk j := fun eq=>noMark h mj (bothEnds me).1 (eq.symm ▸ outer)
    have b : e.2≠w.stalk j := fun eq=>noMark h mj (bothEnds me).2 (eq.symm ▸ outer)
    rw [p.insideMem h mk cab mj seen,p.insideMem h mk cab mj seen,p.real _ me,
      or_iff_right a,or_iff_right b,h.escrow.real j mj _ me]
  intro l ml
  have own : (w.link j).1∈w.stalk j::L.filter (w.sets j) ∧
      (w.link j).2∈w.stalk j::L.filter (w.sets j) := by
    have key (i : Nat) (a : Mark w j i) : i∈w.stalk j::L.filter (w.sets j) := by
      rw [p.insideMem h mk cab mj seen]
      refine ⟨(p.selected mj a).mpr seen,?_⟩
      rcases marks.mp a with e|rfl
      · exact .inl e
      exact .inr ((docket h cab).both mj).1
    exact ⟨key _ (.inl rfl),key _ (.inr rfl)⟩
  by_cases same : j=l
  · subst l
    exact ⟨iff_of_true own.1 own.2,fun _ _ _ _=>own.1⟩
  have a : (w.link l).1≠w.stalk j := fun e=>same
    (oneMark h mj ml (e.symm ▸ outer) (.inl rfl))
  have b : (w.link l).2≠w.stalk j := fun e=>same
    (oneMark h mj ml (e.symm ▸ outer) (.inr rfl))
  constructor
  · have e : w.sets j (w.link l).1=w.sets j (w.link l).2 :=
      Classical.byContradiction (fun ne=>same ((h.escrow.own _ mj _ ml).mp ne))
    rw [p.insideMem h mk cab mj seen,p.insideMem h mk cab mj seen,(p.saved _ ml).1,
      or_iff_right a,or_iff_right b,e]
  intro y my off on
  have loc := (p.insideMem h mk cab mj seen).mp my
  have yes := loc.2.resolve_left (fun eq=>Bool.false_ne_true (off.symm.trans (eq ▸ on)))
  have sub := belowOf h mj cab ml yes on off
  have fur := p.seenBelow h mk cab mj seen
  have no : w.sets l (w.stalk k)=false :=
    Bool.eq_false_iff.mpr (fun e=>Bool.false_ne_true
      ((h.escrow.stalk mk).2.2.symm.trans (fur _ (sub _ e))))
  have inside := (shell h cab).inside ml mj (Ne.symm same) sub
    (Reopen.cabin_iff.mpr (.inr rfl))
  rw [p.insideMem h mk cab mj seen]
  refine ⟨(p.saved l ml).2 _ loc.1 no on,.inr ?_⟩
  rcases (marks (w:=w) (j:=l) (x:=(w.link l).1)).mp (.inl rfl) with eq|eq
  · rw [eq];exact inside
  rw [eq];exact sub _ ((docket h cab).both ml).1

#print axioms subSlice
end Slice
end PortChart.Exit
