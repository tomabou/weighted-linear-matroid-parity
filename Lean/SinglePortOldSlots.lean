import ParityInvariantCarry
/-!
# Recover all previously live ports of a v0.3 Collision

The collision's own gate map uses fresh reserved names for touched cuts.
For those cuts only, we supply their pre-exchange BT2/DF3 data on the
retiring names. The retained cuts, geometric order, placement, positivity
and labels of the other slots all come from the actual collision, not a
separate post-exchange certificate.
-/
namespace SinglePortOldSlots
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityConnectGate ParityConnectSlots
  ParityPeelPass ParityGateSum
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {i j : Nat}

/-- The old names of replaced gates are not in the collision's new-slot list.
The equalities on the retained part do not assume any of the desired
post-normalization matching, price, nonsingularity or witness properties. -/
structure Prior (z : Collision u B B' Q) (g : Nat → Gate Nat) : Prop where
  kept : ∀ k ∈ z.old, g k = z.gate k
  retireR : ((z.new.map g).map Gate.row).Perm z.U
  retireC : ((z.new.map g).map Gate.col).Perm z.W
  ports : ∀ k ∈ z.new, Ports z.dual.S z.dual.cs g k
  secure : ∀ k ∈ z.new, Secure z.M (g k)
  dual : ∀ k ∈ z.new, sep z.dual.S z.dual.q z.dual.cs (g k).row (g k).col =
    z.dual.h (g k).row + z.dual.h (g k).col

def keys (z : Collision u B B' Q) := z.old++z.new

theorem noClash (z : Collision u B B' Q) :
    ((B++z.N)++dummy z).Nodup := by
  have n := (List.nodup_append.mp (layout z).nd).1
  simpa only [dummy,deleted,List.append_assoc] using n

theorem noRealDummy (z : Collision u B B' Q) {i : Nat} (h : i ∈ B++z.N) :
    i ∉ dummy z :=
  fun d => (List.nodup_append.mp (noClash z)).2.2 _ h _ d rfl

theorem wire (ps : List (Gate Nat)) {i : Nat} :
    i ∈ ends (wires ps) ↔ ∃ p ∈ ps, i = p.row ∨ i = p.col := by
  rw [ParityTight.ends_iff]
  constructor
  · rintro ⟨e,he,hi⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ⟨p,hp,hi⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,List.mem_map_of_mem hp,h⟩

variable (a : Prior z g)
include a

theorem ports (h : i ∈ keys z) : Ports z.dual.S z.dual.cs g i := by
  rcases List.mem_append.mp h with old|new
  · have p := z.slots.ports i (List.mem_append_left _ old)
    exact ⟨p.mem,by rw [a.kept _ old]; exact p.same,by rw [a.kept _ old]; exact p.other⟩
  exact a.ports _ new

theorem secure (h : i ∈ keys z) : Secure z.M (g i) := by
  rcases List.mem_append.mp h with old|new
  · rw [a.kept _ old]; exact z.slots.bt2 _ old
  exact a.secure _ new

theorem dual (h : i ∈ keys z) :
    sep z.dual.S z.dual.q z.dual.cs (g i).row (g i).col =
    z.dual.h (g i).row + z.dual.h (g i).col := by
  rcases List.mem_append.mp h with old|new
  · rw [a.kept _ old]; exact z.slots.df3 _ old
  exact a.dual _ new

theorem sides :
    (((keys z).map g).map Gate.row).Perm (z.D++z.U) ∧
    (((keys z).map g).map Gate.col).Perm (z.E++z.W) := by
  have kept : z.old.map g = z.old.map z.gate := List.map_congr_left a.kept
  simp only [keys,List.map_append,kept,z.slots.rows,z.slots.cols]
  exact ⟨a.retireR.append_left _,a.retireC.append_left _⟩

theorem listed :
    (names ((keys z).map g)).Perm (dummy z) := by
  exact ((sides a).1.append (sides a).2).trans (ParityLayout.grouping _ _ _ _)

theorem nodup : (names ((keys z).map g)).Nodup :=
  (listed a).nodup_iff.mpr (List.nodup_append.mp (noClash z)).2.1

theorem onBoard (h : i ∈ keys z) :
    (g i).row ∈ B++(z.D++z.U) ∧ (g i).col ∈ z.N++(z.E++z.W) := by
  have h' := List.mem_map_of_mem (f:=g) h
  exact ⟨List.mem_append_right _ ((sides a).1.mem_iff.mp (List.mem_map_of_mem h')),
    List.mem_append_right _ ((sides a).2.mem_iff.mp (List.mem_map_of_mem h'))⟩

theorem allNames :
    (ends (wires ((keys z).map g))).Perm (dummy z) :=
  (endsNames _).symm.trans (listed a)

theorem covered (h : i ∈ dummy z) :
    ∃ k ∈ keys z, i = (g k).row ∨ i = (g k).col := by
  obtain ⟨p,hp,t⟩ := (wire _).mp ((allNames a).mem_iff.mpr h)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  exact ⟨k,hk,t⟩

theorem ordered : ((keys z).map g).Pairwise Before := by
  have h := ParityCollision.hit z
  have w := ParitySenderCuts.board h.left h.right h.diff h.saved h.marks z.slots h.listed
  obtain ⟨nr,nc,_⟩ := List.nodup_append.mp (nodup a)
  have rows := List.pairwise_map.mp (List.pairwise_map.mp nr)
  have cols := List.pairwise_map.mp (List.pairwise_map.mp nc)
  apply List.pairwise_map.mpr
  exact ((order w.cuts).and (rows.and cols)).imp_of_mem fun r s step =>
    earlier z.slots.lam (ports a r) (ports a s) step.1 (Ne.symm step.2.1) (Ne.symm step.2.2)

theorem subsetNames {ps : List (Gate Nat)} (s : ps.Sublist ((keys z).map g)) :
    (ends (wires ps)).Nodup ∧ ends (wires ps) ⊆ dummy z := by
  have l : (ends (wires ps)).Sublist (ends (wires ((keys z).map g))) :=
    ParityLayout.ends_sub (s.map _)
  have n := (allNames a).nodup_iff.mpr (List.nodup_append.mp (noClash z)).2.1
  exact ⟨n.sublist l, fun _ h => (allNames a).mem_iff.mp (l.subset h)⟩

#print axioms noClash
#print axioms noRealDummy
#print axioms wire
#print axioms ports
#print axioms secure
#print axioms dual
#print axioms sides
#print axioms listed
#print axioms nodup
#print axioms onBoard
#print axioms allNames
#print axioms covered
#print axioms ordered
#print axioms subsetNames
end SinglePortOldSlots
