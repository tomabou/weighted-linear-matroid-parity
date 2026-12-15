import PortChartProxy

/-!
# Raw, augmentation-ready proposal on the current normalized shelf

The dummy layout has a reversed retained prefix, since the ledger
prepends each new ancestor and repair takes children first. The
selected rows and columns themselves stay in physical shelf order.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

structure Topology (w : Books P) : Prop where
  lam : Laminar w.sets w.cs
  order : w.cs.reverse.Pairwise (fun i j => ¬ Below w.sets j i)

/-- The old tip is isolated from the complementary exterior except
for its own bud. This is directional BT2 on the *current* shelf. -/
def ProtectedLinks [Field F] (a : Desk F P) (w : Books P) :=
  ∀ k ∈ w.cs, a.shelf.M (w.link k).1 (w.link k).2 ≠ 0 ∧
    (if w.sets k (w.link k).1 then
      ∀ j, w.sets k j = false → a.shelf.M (w.link k).1 j ≠ 0 → j = (w.link k).2
    else
      ∀ i, w.sets k i = false → a.shelf.M i (w.link k).2 ≠ 0 → i = (w.link k).1)

def Books.patch [IntModule P] [LE P] [DecidableEq P]
    (w : Books P) (a : Desk F P) (L : List Nat) : Proposal F (Lex P) :=
  let c := a.shelf
  ⟨c.B,c.N,swap c.B c.N L,swap c.N c.B L,
   (stay c.D L).reverse,(stay c.E L).reverse,take c.D L,take c.E L,
   stay c.B L,take c.B L,take c.N L,w.retained L,w.replacements L,
   w.namesGate a.vacant L,c.M,c.K,w.zones a.vacant,w.cs,w.p,w.q⟩

theorem swapOrder (A L : List Nat) : A.Perm ((stay A L).reverse ++ take A L) :=
  (ParityBare.split A L).trans ((List.reverse_perm _).symm.append_right _)

theorem formerOrder {F : Type} (c : ForestLine.Executable.Shelf F) (L : List Nat) :
    c.axes.Perm ((c.B++c.N)++((stay c.D L).reverse++(stay c.E L).reverse)++
      (take c.D L ++ take c.E L)) := by
  have q := ((swapOrder c.D L).append (swapOrder c.E L)).trans (grouping _ _ _ _)
  rw [List.append_assoc (c.B++c.N)]
  exact (grouping _ _ _ _).trans (q.append_left _)

theorem cloneLam (w : Books P) (n : Nat) (t : Topology w) :
    Laminar (w.zones n) w.cs := by
  intro i mi j mj
  rcases t.lam i mi j mj with l|l|l
  · exact .inl (fun _ m => l _ m)
  · exact .inr (.inl (fun _ m => l _ m))
  exact .inr (.inr (fun _ m => l _ m))

theorem sepAt [IntModule P] {S : Nat → Nat → Bool} {q : Nat → P} {cs : List Nat}
    (nd : cs.Nodup) (sole : ∀ l ∈ cs, S l i ≠ S l j ↔ l = k) :
    sep S q cs i j = if k ∈ cs then q k else 0 := by
  induction cs with
  | nil => simp [sep]
  | cons b bs ih =>
    have ⟨off,n⟩ := List.nodup_cons.mp nd
    have tail := ih n (fun _ m => sole _ (List.mem_cons_of_mem _ m))
    rw [sep,tail]
    by_cases e : b=k
    · subst b
      rw [ite_eq_right ((sole _ List.mem_cons_self).mpr rfl),ite_eq_right off,
        ite_eq_left List.mem_cons_self,AddCommMonoid.add_zero]
    have eq : S b i = S b j :=
      Classical.byContradiction (fun z => e ((sole _ List.mem_cons_self).mp z))
    rw [ite_eq_left eq,AddCommMonoid.zero_add]
    simp [Ne.symm e]

#print axioms swapOrder
#print axioms formerOrder
#print axioms cloneLam
#print axioms sepAt

namespace Network
variable (h : Network u a mark w)
include h

theorem cloneOrder (top : Topology w) :
    w.cs.reverse.Pairwise (fun i j => ¬ Below (w.zones a.vacant) j i) := by
  have changeBase : ∀ i ∈ w.cs.reverse, ∀ j ∈ w.cs.reverse, ¬Below w.sets j i →
      ¬Below (w.zones a.vacant) j i := by
    intro i _ j mj ne new
    apply ne
    intro l yes
    have live := h.loc.scope _ (List.mem_reverse.mp mj) _ yes
    rw [←w.oldZone (a:=a) live] at yes ⊢
    exact new _ yes
  exact top.order.imp_of_mem (fun m n q => changeBase _ m _ n q)

theorem priorLabels (m : w.Visits L) :
    ((w.retained L).map (w.namesGate a.vacant L)).map Gate.row = (stay a.shelf.D L).reverse ∧
    ((w.retained L).map (w.namesGate a.vacant L)).map Gate.col = (stay a.shelf.E L).reverse := by
  obtain ⟨_,_,d₁,d₂⟩ := m.subLists h
  rw [List.map_map,List.map_map,d₁,d₂,←List.map_reverse,←List.map_reverse,
    ←List.filter_reverse]
  exact ⟨List.map_congr_left (fun _ m => (h.unvisited m).1),
    List.map_congr_left (fun _ m => (h.unvisited m).2)⟩

theorem priorSecure [Field F] (sp : a.shelf.Sparse) (protect : ProtectedLinks a w)
    (m : k ∈ w.retained L) : Secure a.shelf.M (w.namesGate a.vacant L k) := by
  have mk := ((w.retainedAt L).mp m).1
  obtain ⟨pay,guard⟩ := protect k mk
  obtain ⟨row,col⟩ := h.unvisited m
  obtain ⟨_,_,tip,read,_⟩ := h.gateway L mk
  refine ⟨by unfold Pivot; rw [row,col]; exact pay,?_⟩
  rw [tip]
  split
  next side =>
    rw [ite_eq_left side] at guard
    intro j unmarked ne
    apply Classical.byContradiction
    intro nz
    rw [row] at nz
    have atJ := List.mem_append_right a.shelf.rows (sp.2 _ _ nz).2
    have off : w.sets k j = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact Bool.false_ne_true (unmarked.symm.trans ((read _).mpr
        ((w.oldZone (a:=a) atJ k).trans (yes.trans side.symm))))
    exact ne ((guard j off nz).trans col.symm)
  next side =>
    rw [ite_eq_right side] at guard
    intro i marked ne
    apply Classical.byContradiction
    intro nz
    rw [col] at nz
    have atI := List.mem_append_left a.shelf.cols (sp.2 _ _ nz).1
    have off := ((w.oldZone (a:=a) atI k).symm.trans
      ((read _).mp marked)).trans (Bool.eq_false_iff.mpr side)
    exact ne ((guard i off nz).trans row.symm)

theorem labels [IntModule P] [LE P] [DecidableEq P] (sp : a.shelf.axes.Nodup)
    (m : w.Visits L) :
    let b := w.patch a L
    ParityConnectLabels.Layout b.B b.N b.B' b.N' b.D b.E b.U b.W
      ((b.new.map b.gate).map Gate.col) ((b.new.map b.gate).map Gate.row) b.H b.R b.Z :=
  ⟨ParityBare.split _ _,.refl _,ParityBare.live _ _ _,fun _ m =>
    (List.mem_filter.mp m).1, m.equal h,
    ((formerOrder a.shelf L).append_right _).nodup_iff.mp (h.allocated sp)⟩

#print axioms cloneOrder
#print axioms priorLabels
#print axioms priorSecure
#print axioms labels
end Network
end PortChart.Exit
