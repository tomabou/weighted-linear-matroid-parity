import PortChartOldCross
import PortChartGaugeOldReady

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable
open Spine (depths)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {k i j l x y : Nat}


/-- The laminar dual identities used also while a newly made cut still
has zero charge. -/
structure Docket (w : Books P) : Prop where
  shape : Topology w
  nd : w.cs.Nodup
  own : ∀ i∈w.cs,∀ j∈w.cs,w.sets i (w.link j).1≠w.sets i (w.link j).2 ↔ i=j
  due : ∀ i∈w.cs,w.p (w.link i).1+w.p (w.link i).2=w.q i

theorem Docket.both (a : Docket w) (m : k∈w.cs) :
    w.sets k (tip w k)=true ∧ w.sets k (bud w k)=false ∧
    w.p (tip w k)+w.p (bud w k)=w.q k := by
  have ne := (a.own k m k m).mpr rfl
  have due := a.due _ m
  unfold tip bud
  cases e : w.sets k (w.link k).1 <;> cases d : w.sets k (w.link k).2 <;>
    simp [e,d] at ne ⊢ <;> grind

theorem Docket.door (a : Docket w) (m : k∈w.cs) (n : i∈w.cs) :
    w.sets i (bud w k) ≠ w.sets i (tip w k) ↔ i=k := by
  unfold tip bud
  split
  · exact ne_comm.trans (a.own _ n _ m)
  exact a.own _ n _ m

theorem Docket.below (a : Docket w) (m : k∈w.cs) (n : i∈w.cs)
    (on : w.sets i (tip w k)=true) : Below w.sets k i := by
  by_cases ik : i=k
  · exact ik ▸ (fun _ h=>h)
  have same : w.sets i (bud w k)=w.sets i (tip w k) :=
    Classical.byContradiction (fun neq=>ik ((a.door m n).mp neq))
  rcases a.shape.lam _ m _ n with l|l|no
  · exact l
  · exact False.elim (Bool.false_ne_true ((a.both m).2.1.symm.trans (l _ (same.trans on))))
  exact False.elim (Bool.false_ne_true ((no _ (a.both m).1).symm.trans on))

theorem Docket.inside (a : Docket w) (m : k∈w.cs) (x : w.sets k i=true) :
    sep w.sets w.q w.cs (tip w k) i=depths w i - depths w (tip w k) :=
  ParityShieldPort.diff (fun _ n yes=>a.below m n yes _ x)

theorem Docket.height (a : Docket w) (m : k∈w.cs) :
    depths w (tip w k)=ancestorPay w k+w.q k := by
  have v := (ParityClose.charge w.sets w.q w.cs k (bud w k) (tip w k) a.nd
    (fun _ n=>a.door m n)).1 m
  have d : sep w.sets w.q w.cs (bud w k) (tip w k) =
      depths w (tip w k)-ancestorPay w k := by
    apply ParityShieldPort.diff
    intro i n h
    apply Classical.byContradiction
    intro miss
    have same := (a.door m n).mp (fun eq=>miss (eq.symm.trans h))
    subst i
    exact miss (a.both m).1
  grind only

theorem Docket.fromTip (a : Docket w) (m : k∈w.cs) :
    H w (tip w k)=start w k := by
  have q := (a.both m).2.2
  have x := a.height m
  rw [start]
  change w.p (tip w k)-depths w (tip w k)=
    -(w.p (bud w k)-ancestorPay w k)-(ancestorPay w k+ancestorPay w k)
  grind only

theorem Docket.startTip (a : Docket w) (m : k∈w.cs) :
    start w k+ancestorPay w k+w.q k=w.p (tip w k) := by
  have q := (a.both m).2.2
  rw [start]
  change -(w.p (bud w k)-ancestorPay w k)-(ancestorPay w k+ancestorPay w k)+_+_ = _
  grind only

theorem Docket.noBud (a : Docket w) (m : k∈w.cs) (v : w.sets k i=true)
    (t : sep w.sets w.q w.cs i (bud w k) = w.p i + w.p (bud w k)) :
    H w i-start w k=0 := by
  rw [ParityTight.sep_symm] at t
  have d : sep w.sets w.q w.cs (bud w k) i = depths w i - ancestorPay w k := by
    apply ParityShieldPort.diff
    intro j n yes
    by_cases e : j=k
    · exact e ▸ v
    have same : w.sets j (bud w k)=w.sets j (tip w k) :=
      Classical.byContradiction (fun ne=>e ((a.door m n).mp ne))
    exact a.below m n (same.symm.trans yes) _ v
  rw [start]
  change w.p i-depths w i-(-(w.p (bud w k)-ancestorPay w k)-
    (ancestorPay w k+ancestorPay w k))=0
  grind only

variable [Field F]
theorem Docket.full {g : Tray F} (a : Docket w) (p : Pivot g w k i) :
    H w i-start w k= -(w.p (tip w k)+w.p (tip w k)) := by
  have v := (a.inside p.key p.inside).symm.trans p.tight
  have t := a.fromTip p.key
  change w.p (tip w k)-depths w (tip w k) = _ at t
  change w.p i-depths w i-start w k=_
  grind only

variable [DecidableEq F] [LE P] [DecidableLE P] {sc : Scalars P}
variable {g : Tray F}

theorem Docket.vault (v : Vault sc u g w) : Docket w :=
  ⟨v.top,v.unique,v.own,v.due⟩

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem Docket.original (v : h.Sound sc u s w) : Docket h.ledger :=
  ⟨v.cards.shape,v.phase.base.escrow.unique,v.phase.base.escrow.own,v.phase.base.escrow.due⟩

#print axioms Docket.both
#print axioms Docket.door
#print axioms Docket.below
#print axioms Docket.inside
#print axioms Docket.height
#print axioms Docket.fromTip
#print axioms Docket.startTip
#print axioms Docket.noBud
#print axioms Docket.full
#print axioms Docket.vault
#print axioms Docket.original
end PortChart.Exit.Reopen.Gauge
