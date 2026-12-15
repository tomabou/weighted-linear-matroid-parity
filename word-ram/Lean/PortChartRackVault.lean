import PortChartRackMask
import PortChartHarvestSeal

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

/-- The physical shelf and the nonempty-bud ledger immediately after
an augmentation. No new search labels have yet been assigned. -/
structure Vault (sc : Scalars P) (u : Input F P) (g : ForestLine.Executable.Shelf F)
    (w : Books P) : Prop where
  grounded : g.Grounded (normalized u) u.rows (ends (graph u))
  layout : g.Layout w.ds
  top : Topology w
  strict : w.paidAll
  secure : ∀ k ∈ w.cs, g.M (w.link k).1 (w.link k).2 ≠ 0 ∧
    (if w.sets k (w.link k).1 then
      ∀ j, w.sets k j = false → g.M (w.link k).1 j ≠ 0 → j = (w.link k).2
    else
      ∀ i, w.sets k i = false → g.M i (w.link k).2 ≠ 0 → i = (w.link k).1)
  ff : ∀ e∈graph u,col g.rows w.p e.1 + col g.rows w.p e.2=tagged sc u e
  due : ∀ k∈w.cs,w.p (w.link k).1+w.p (w.link k).2=w.q k
  dual : ForestLine.CutShear.Feasible w.sets w.q w.cs w.p g.M
  unique : w.cs.Nodup
  own : ∀ k∈w.cs,∀ l∈w.cs,w.sets k (w.link l).1≠w.sets k (w.link l).2 ↔ k=l
  real : ∀ k∈w.cs,∀ e∈graph u,w.sets k e.1=w.sets k e.2
  scope : ∀ k∈w.cs,∀ i,w.sets k i=true → i∈g.axes

theorem Harvest.Sound.vault (a : h.Sound sc u s w) :
    Vault sc u (rack h.board) (reserve h.board) := by
  let b := h.board
  let q := a.annotation
  let c := a.capital
  have g : (rack b).Grounded (normalized u) u.rows (ends (graph u)) := q.grounded c a.part
  have axis : ∀ x∈ends (graph u), x∈(rack b).axes := by
    intro x m
    rcases List.mem_append.mp (g.part.subset m) with r|l
    · exact List.mem_append_left _ (List.mem_append_left _ r)
    exact List.mem_append_right _ (List.mem_append_left _ l)
  refine ⟨g,q.layout,⟨q.laminar,q.nesting⟩,?_,?_,?_,?_,?_,
    q.rosterOrder.nodup_iff.mpr q.ids,fun _ m _ n => q.own m n,?_,?_⟩
  · exact fun _ mk=>a.paid _ (q.rosterOrder.subset mk)
  · intro k mk
    have m : k∈b.cs := q.rosterOrder.subset mk
    obtain ⟨port,loc⟩ := q.indexed m
    obtain ⟨nz,left,right⟩ := c.full _ port
    refine ⟨nz,?_⟩
    change if mask b k (twin b k).1 then
       ∀ j,mask b k j=false → b.table (twin b k).1 j≠0 → j=(twin b k).2
      else ∀ i,mask b k i=false → b.table i (twin b k).2≠0 → i=(twin b k).1
    rw [maskAxis b k (q.twinIn m).1]
    unfold twin
    rw [(ParityConnectGate.side loc).1]
    split
    next tip =>
      intro j off ne
      have live : j∈(rack b).axes := List.mem_append_right _ (g.sparse.2 _ _ ne).2
      rw [maskAxis b k live] at off
      have n : (b.active k).mark j=false := by
        apply Bool.eq_false_iff.mpr
        intro eq;exact Bool.false_ne_true (off.symm.trans ((loc.same j).mp (eq.trans tip.symm)))
      exact Classical.byContradiction (fun d=>ne (left j n d))
    next side =>
      have tip := Bool.eq_false_iff.mpr side
      intro i off ne
      have live : i∈(rack b).axes := List.mem_append_left _ (g.sparse.2 _ _ ne).1
      rw [maskAxis b k live] at off
      have n : (b.active k).mark i=true := by
        cases eq : (b.active k).mark i with
        | true => rfl
        | false => exact False.elim <| Bool.false_ne_true (off.symm.trans ((loc.same i).mp (eq.trans tip.symm)))
      exact Classical.byContradiction (fun d=>ne (right i n d))
  · intro e me
    change col (rack b).rows b.signed e.1 + col (rack b).rows b.signed e.2 = tagged sc u e
    simp only [col,(rackRows b).mem_iff]
    exact a.df1 _ me
  · exact fun _ m=>c.df3 _ (q.rosterOrder.subset m)
  · intro i j nz
    have ⟨l,r⟩:=g.sparse.2 i j nz
    have e:=q.separation (List.mem_append_left _ l) (List.mem_append_right _ r)
    exact e.symm ▸ c.df2 _ _ nz
  · intro k mk e me
    have l := axis e.1 (ParityTight.ends_iff.mpr ⟨e,me,.inl rfl⟩)
    have r := axis e.2 (ParityTight.ends_iff.mpr ⟨e,me,.inr rfl⟩)
    exact (maskAxis b k l).trans ((a.keepReal (q.rosterOrder.subset mk) e me).trans
      (maskAxis b k r).symm)
  exact fun _ _ _ mi=>(maskLive b mi).1

#print axioms Harvest.Sound.vault
end PortChart.Exit
