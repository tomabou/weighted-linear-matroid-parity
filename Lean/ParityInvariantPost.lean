import ParityInvariant

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Reading the repaired matrix as the next signed panel. No second
choice of an inverse, matching, or extension of the prices is made. -/
namespace ParityInvariantPost
open Lean.Grind ParityCode ParityBridge ParityBud ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariantPrice ParityInvariantCuts
  ParityPeelPass ParityPeelMixed ParityConnectGate ParityConnectSlots
  ParityInvariant

variable {F P Q : Type} [Field F] {X C : List Nat} {M : Nat → Nat → F}

def Panel (M : Nat → Nat → F) (X C : List Nat) :=
  ∀ i j, M i j ≠ 0 → i ∈ X ∧ j ∈ C

theorem trimmed (M : Nat → Nat → F) (X C : List Nat) : Panel (pad X C M) X C := by
  intro i j nz
  unfold pad at nz
  split at nz
  · assumption
  · contradiction

theorem repaired (p : Gate Nat) (s : Panel M X C) : Panel (fix M p) X C := by
  intro i j m
  have zero (a b : Nat) (o : a ∉ X ∨ b ∉ C) : M a b = 0 := by
    apply Classical.byContradiction
    intro h
    have := s a b h
    grind
  by_cases l : i ∈ X
  · by_cases r : j ∈ C
    · exact ⟨l,r⟩
    have a := zero i j (.inr r)
    have b := zero p.row j (.inr r)
    simp only [fix,ParityInsertFlow.cols,ParityInsertFlow.rows,coeffC,b,a,
      Field.div_eq_mul_inv] at m
    grind
  have a := zero i j (.inl l)
  have b := zero i p.col (.inl l)
  simp only [fix,ParityInsertFlow.cols,ParityInsertFlow.rows,coeffR,b,a,
    Field.div_eq_mul_inv] at m
  grind

theorem normalized (ps : List (Gate Nat)) (s : Panel M X C) : Panel (run M ps) X C := by
  induction ps generalizing M with
  | nil => exact s
  | cons p ps ih => exact ih (repaired p s)

variable [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q] {u : Input F P}
  {B B' : List Nat} (z : Collision u B B' Q)

def gates := z.old.map z.gate ++ replacements z
def active := prepare z.dual.S z.gate (z.R++z.U) (z.Z++z.W)
def T := (replacements z).map Gate.row
def C' := (replacements z).map Gate.col
def rows := B'++(z.D++T z)
def cols := z.N'++(z.E++C' z)

def output (G : Nat → Nat → F) := run (current B' z.N' z.D z.E (T z) (C' z) G)
    (program (z.old.map z.gate) (replacements z))

theorem supported (G : Nat → Nat → F) :
    Panel (output z G) (rows z) (cols z) :=
  normalized _ (trimmed _ _ _)

theorem disjoint {j : Nat} (m : j ∈ cols z) : j ∉ rows z := by
  have r := ParityCollision.hit z
  have w := ParitySenderCuts.board r.left r.right r.diff r.saved r.marks z.slots r.listed
  exact fun e => ParityConnectLabels.separate (ParityConnect.relabel w) j m
    (List.mem_append_left _ e)

theorem positioned {p : Gate Nat} (m : p ∈ gates z) :
    p.row ∈ rows z ∧ p.col ∈ cols z := by
  rcases List.mem_append.mp m with old|fresh
  · rw [rows,cols,←z.slots.rows,←z.slots.cols]
    exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem old)),
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem old))⟩
  exact ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem fresh)),
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem fresh))⟩

theorem indexed {k : Nat} (m : k ∈ z.old++z.new) :
    active z k ∈ gates z ∧ Ports z.dual.S z.dual.cs (active z) k := by
  refine ⟨?_,carried (z.slots.ports _ m)⟩
  rcases List.mem_append.mp m with old|fresh
  · unfold active prepare
    rw [if_pos (z.slots.missed k old)]
    exact List.mem_append_left _ (List.mem_map_of_mem old)
  exact List.mem_append_right _ (List.mem_map_of_mem fresh)

theorem signed {h : Nat → Q} (i j : Nat) (hi : i ∈ rows z) (hj : j ∈ cols z) :
    post z h i + post z h j = -unsigned z h i + unsigned z h j := by
  change ParityDecode.signed (rows z) (unsigned z h) i +
    ParityDecode.signed (rows z) (unsigned z h) j = _
  rw [ParityDecode.signed,if_pos hi,ParityDecode.signed,if_neg (disjoint z hj)]

theorem df2 {h : Nat → Q} {G : Nat → Nat → F}
    (d : ParityFixDual.Feas (output z G) (sep z.dual.S z.dual.q z.dual.cs) (unsigned z h))
    (i j : Nat) (nz : output z G i j ≠ 0) :
    sep z.dual.S z.dual.q z.dual.cs i j ≤ post z h i + post z h j := by
  have ⟨a,b⟩ := supported z G i j nz
  rw [signed z _ _ a b]
  exact d _ _ nz

theorem df3 {h : Nat → Q} {m : Nat → Nat}
    (nd : z.dual.cs.Nodup) (up : Updated z m h)
    (k : Nat) (hk : k ∈ z.old++z.new) :
    post z h (active z k).row + post z h (active z k).col = z.dual.q k := by
  obtain ⟨mem,port⟩ := indexed z hk
  obtain ⟨a,b⟩ := positioned z mem
  have fee := (ParityClose.charge z.dual.S z.dual.q z.dual.cs k
    (active z k).row (active z k).col nd (fun _ e => splitKey port e)).1 port.mem
  rw [signed z _ _ a b,←fee]
  exact (up.2.2 _ mem).symm

#print axioms trimmed
#print axioms repaired
#print axioms normalized
#print axioms supported
#print axioms disjoint
#print axioms positioned
#print axioms indexed
#print axioms signed
#print axioms df2
#print axioms df3
end ParityInvariantPost
