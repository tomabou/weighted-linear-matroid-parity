import LocalReserve
/-! Reservation is observationally neutral on all old live names. In
particular every weighted gap, charged-cut test on occupied labels,
axis assignment, coefficient chart and waiting witness is preserved. -/
namespace LocalReserve
open Lean.Grind ParityBud ParityCode ParityConnectGate ParityShieldTerm ParityProgressShape
  RebuildGeometry RebuildMove RebuildLive RebuildLimbs RebuildChildren RebuildPrices
  RebuildGateGeometry RebuildScan RebuildGraftDual RebuildSlack RebuildPartition
  RebuildGraft RebuildMachine RebuildHistory RebuildFamily RebuildProgram RebuildRep
  RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram LocalUnits
variable {F P : Type} [IntModule P] [DecidableEq P] {s : State F P}
  {H J i j k x v : Nat} {U : Nat → Bool} {up : Bool}
  {rs X Y cs vs : List Nat}

theorem sameSep (sub : cs ⊆ s.cs) (a : i ∈ s.w.panel) (b : j ∈ s.w.panel) :
    sep (cuts s H U up) s.p.q cs i j = sep s.w.S s.p.q cs i j := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    have m := sub (List.mem_cons_self (a:=k))
    rw [sep,sep,ih (fun _ p => sub (List.mem_cons_of_mem _ p))]
    by_cases nz : s.p.q k ≠ 0
    · rw [existing m (.inr nz),existing m (.inr nz),fix a,fix b]
    simp [show s.p.q k = 0 from Classical.byContradiction nz]

theorem samePop (m : k ∈ s.cs) (nz : s.p.q k ≠ 0) (a : vs ⊆ s.w.panel) :
    pop (cuts s H U up k) vs = pop (s.w.S k) vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [pop,pop,existing m (.inr nz),fix (a List.mem_cons_self),
      ih (fun _ h => a (List.mem_cons_of_mem _ h))]

theorem sameFloor (sub : cs ⊆ s.cs) (a : vs ⊆ s.w.panel) :
    floorCost (cuts s H U up) s.p.q cs vs = floorCost s.w.S s.p.q cs vs := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,floorCost,ih (fun _ p => sub (List.mem_cons_of_mem _ p))]
    by_cases nz : s.p.q k ≠ 0
    · rw [samePop (sub List.mem_cons_self) nz a]
    rw [show s.p.q k = 0 from Classical.byContradiction nz,ParityTight.copies_zero,
      ParityTight.copies_zero]

theorem sameSlot (m : j ∈ s.w.keys) :
    slot (reserve s H U up).w j x ↔ slot s.w j x := by
  change (x = (wires s j).1 ∨ x = (wires s j).2) ↔ _
  rw [oldWire m]; rfl

theorem footprint (a : Footprint s.w J v vs) :
    Footprint (reserve s H U up).w J v vs := by
  refine ⟨a.parent,a.vertex,a.nd,by rw [panel]; exact a.panel,?_,a.complete,?_⟩
  · intro x h
    have m : x ∈ s.w.panel := by
      rcases List.mem_cons.mp h with rfl|n
      · exact List.mem_append_left _ a.vertex
      exact a.panel n
    exact (old a.parent m).trans (a.inside _ h)
  intro j m i u
  change j ∈ s.w.keys at m
  have sl := (sameSlot m).mp u
  change i ∈ vs ↔ cuts s H U up J i = true
  rw [old a.parent (List.mem_append_right _ (slotEnd m sl))]
  exact a.stored _ m _ sl

theorem known (h : J ∈ s.w.keys) (a : Known s J) : Known (reserve s H U up) J := by
  intro k m nz ne low
  change k ∈ s.cs at m
  exact a k m nz ne ((oldBelow m (s.keys h) (.inr nz) (.inl h)).mp low)

theorem pending (m : H ∈ s.w.keys) (n : J ∈ s.w.keys) (p : Pending s.w H J) :
    Pending (reserve s H U up).w H J :=
  p.imp ((oldBelow (s.keys m) (s.keys n) (.inl m) (.inl n)).mpr)
    (oldApart (s.keys m) (s.keys n) (.inl m) (.inl n))

variable [Field F]

theorem live (w : Live s J v X Y) : Live (reserve s H U up) J v X Y := by
  refine ⟨⟨footprint w.1.foot,w.1.det,?_⟩,?_⟩
  · change price s.p.a (X++Y) - floorCost (cuts s H U up) s.p.q s.cs (X++Y) = 0
    rw [sameFloor (List.Subset.refl _) w.1.foot.panel]
    exact w.1.gap
  intro j m
  change j ∈ s.w.keys at m
  change ((wires s j).1 ∈ X ↔ cuts s H U up J (wires s j).1 = true) ∧
    ((wires s j).2 ∈ Y ↔ cuts s H U up J (wires s j).2 = true)
  rw [oldWire m,old w.1.foot.parent (left m),old w.1.foot.parent (right m)]
  exact w.2 j m

theorem rep {T : Type} {A : T → Nat → F} {rows : List T} {B N : List Nat}
    {K : Nat → Nat → F} (h : BT1 s A rows B N K) :
    BT1 (reserve s H U up) A rows B N K := by
  refine ⟨h.1,?_⟩
  change ParityBridge.Represents A rows B N (ParityLayout.dr (s.w.keys.map (wires s)))
    (ParityLayout.dc (s.w.keys.map (wires s))) s.M K
  rw [sameWires]
  exact h.2

theorem axis {B N : List Nat} (h : Axis s B N) : Axis (reserve s H U up) B N := by
  intro i j m
  change i ∈ B ++ ParityLayout.dr (s.w.keys.map (wires s)) ∧
    j ∈ N ++ ParityLayout.dc (s.w.keys.map (wires s))
  rw [sameWires]
  exact h _ _ m

variable [LE P]

theorem health (h : Healthy s) : Healthy (reserve s H U up) := by
  refine ⟨⟨s.keys,s.nd,?_,h.valid.nonneg,?_,?_⟩,coherent h.coherent,?_,?_,h.simple⟩
  · intro i j nz
    rw [panel]
    exact h.valid.support i j nz
  · intro i j nz
    obtain ⟨a,b⟩ := h.valid.support i j nz
    change sep (cuts s H U up) s.p.q s.cs i j ≤ _
    rw [sameSep (List.Subset.refl _) a b]
    exact h.valid.dual i j nz
  · intro k m
    change k ∈ s.w.keys at m
    change s.p.a (wires s k).1 + s.p.a (wires s k).2 = s.p.q k
    rw [oldWire m]
    exact h.valid.paid k m
  · intro k m
    change k ∈ s.w.keys at m
    obtain ⟨i,r,t⟩ := h.occupied _ m
    exact ⟨i,r,(old m (List.mem_append_left _ r)).trans t⟩
  intro k m
  change k ∈ s.w.keys at m
  constructor
  · change s.M (wires s k).1 (wires s k).2 ≠ 0
    rw [oldWire m]; exact (h.guards k m).1
  intro i j edge sl
  have ij : i ∈ s.w.panel ∧ j ∈ s.w.panel := by
    rcases edge with nz|nz
    · exact h.valid.support _ _ nz
    exact (h.valid.support _ _ nz).symm
  change cuts s H U up k i = cuts s H U up k j ∨ _
  rw [old m ij.1,old m ij.2,sameSlot m]
  exact (h.guards k m).2 _ _ edge ((sameSlot m).mp sl)

theorem ongoing (a : Active s rs) : Active (reserve s H U up) rs := by
  refine ⟨health a.toHealthy,?_⟩
  intro J h
  obtain ⟨m,all⟩ := a.pending _ h
  refine ⟨m,?_⟩
  intro i r t
  change i ∈ ends s.w.G at r
  change cuts s H U up J i = true at t
  rw [old m (List.mem_append_left _ r)] at t
  obtain ⟨X,Y,l⟩ := all _ r t
  exact ⟨X,Y,live l⟩

#print axioms sameSep
#print axioms samePop
#print axioms sameFloor
#print axioms sameSlot
#print axioms footprint
#print axioms known
#print axioms pending
#print axioms live
#print axioms rep
#print axioms axis
#print axioms health
#print axioms ongoing

end LocalReserve
