import ParityInvariantPrice

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Proving that the final ledger can be read in the dummy-pair order.
Zero-price cuts may be discarded. Neither the success of the same scan
nor the equality of the two cut-list orders is an input. -/
namespace ParityInvariantCuts
open Lean.Grind ParityCode ParityBridge ParityBud ParityLayout ParityPad
  ParityCollision ParityDefect ParityDecode ParityConnectLabels ParityConnectGate

variable {F P Q : Type} {u : Input F P} {e : Nat × Nat} {s : Nat → Bool}

/-- A description of a cut by leaves (complete real lines and individual
dummy labels) and finite unions. The numbering convention only applies to
the real ends. The unused labels can have arbitrary membership. -/
inductive Cut (u : Input F P) : (Nat → Bool) → Prop where
  | none : Cut u (fun _ => false)
  | real (i : Nat) : Cut u (fun j => decide (j/2 = i))
  | dummy (j : Nat) (off : j ∉ ends (lines u)) : Cut u (fun k => decide (j = k))
  | union {s t : Nat → Bool} (a : Cut u s) (b : Cut u t) : Cut u (fun j => s j || t j)
  | change {s t : Nat → Bool} (a : Cut u s) (same : ∀ j ∈ ends (lines u), t j = s j) :
      Cut u t

theorem whole (c : Cut u s) (he : e ∈ lines u) : s e.1 = s e.2 := by
  have x : e.1 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩
  have y : e.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩
  induction c with
  | none => rfl
  | real i =>
    have h : ∃ j, e = pair j := by
      rcases List.mem_append.mp he with h|h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;>
        exact ⟨j,rfl⟩
    obtain ⟨j,rfl⟩ := h
    simp only [pair,show 2*j/2 = (2*j+1)/2 by omega]
    exact decide_eq_decide.mpr Iff.rfl
  | dummy j off =>
    simp [show j ≠ e.1 from fun a => off (a ▸ x),show j ≠ e.2 from fun a => off (a ▸ y)]
  | union _ _ p q => simp only [p,q]
  | change _ h ih => rw [h _ x,h _ y,ih]

variable [IntModule Q] {q : Nat → Q} {S : Nat → Nat → Bool}
  {cs ds : List Nat} {i j : Nat}

theorem permutation (p : cs.Perm ds) : sep S q cs i j = sep S q ds i j := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [sep,sep,ih]
  | swap a b xs => rw [sep,sep,sep,sep]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem pruning (nc : cs.Nodup) (nd : ds.Nodup) (sub : ds ⊆ cs)
    (free : ∀ k ∈ cs, k ∉ ds → q k = 0) :
    sep S q cs i j = sep S q ds i j := by
  induction ds generalizing cs with
  | nil =>
    clear nd sub
    induction cs with
    | nil => rfl
    | cons k ks ih =>
      rw [sep,sep,free _ List.mem_cons_self (by simp),
        ih (List.nodup_cons.mp nc).2 (fun _ m => free _ (List.mem_cons_of_mem _ m))]
      rw [sep]; grind
  | cons k ks ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have mem := sub (List.mem_cons_self (a:=k))
    have in_tail : ks ⊆ cs.erase k := by
      intro z hz
      exact nc.mem_erase_iff.mpr ⟨fun h => off (h ▸ hz), sub (List.mem_cons_of_mem _ hz)⟩
    have zero : ∀ j ∈ cs.erase k, j ∉ ks → q j = 0 := by
      intro j hj out
      obtain ⟨ne,h⟩ := nc.mem_erase_iff.mp hj
      exact free j h (by simp [ne,out])
    rw [permutation (List.perm_cons_erase mem),sep,sep,ih (nc.erase k) tail in_tail zero]

variable [Field F] [DecidableEq F] [DecidableEq Q] [LE Q] [LT Q]
  {B B' : List Nat} (z : Collision u B B' Q)

/-- Each positive cut is either normal with a retained slot, normal with
a visited dummy end inside the cut, or contains a source line. -/
structure Shape (z : Collision u B B' Q) : Prop where
  nd : z.dual.cs.Nodup
  cut : ∀ k ∈ z.dual.cs, Cut u (z.dual.S k)
  active : ∀ k ∈ z.dual.cs, 0 < z.dual.q k →
    k ∈ z.old ∨ (∃ i ∈ z.U++z.W, z.dual.S k i = true) ∨
      ∃ e ∈ lines u, single B e = true ∧ z.dual.S k e.1 = true

def Covers :=
  ∀ k ∈ z.dual.cs, 0 < z.dual.q k → k ∈ z.old++z.new

theorem stored : z.old++z.new ⊆ z.dual.cs :=
  fun _ m => (z.slots.ports _ m).mem

theorem unique : (z.old++z.new).Nodup := by
  have r := ParityCollision.hit z
  have w := ParitySenderCuts.board r.left r.right r.diff r.saved r.marks z.slots r.listed
  exact (ParityConnectSlots.order w.cuts).imp fun {i j} a e =>
    a (by subst j; exact fun _ b => b)

theorem cover (d : Shape z) (done : defect B' (lines u) = 0) : Covers z := by
  intro k hk pos
  rcases d.active k hk pos with old|dummy|src
  · exact List.mem_append_left _ old
  · obtain ⟨i,m,b⟩ := dummy
    apply List.mem_append_right
    refine (z.slots.select k).mpr ⟨hk,pos,?_⟩
    intro no
    exact (ParityTight.zero _).mp no i (by simp only [List.mem_append] at m ⊢; grind) b
  · obtain ⟨e,he,one,inside⟩ := src
    have zero : single B' e = false := by simp [single,partners done e he]
    rw [toggle_pair (labels z.slots.labels),one] at zero
    have mem : e.1 ∈ z.R++z.Z ∨ e.2 ∈ z.R++z.Z := by
      by_cases a : e.1 ∈ z.R++z.Z
      · exact .inl a
      by_cases b : e.2 ∈ z.R++z.Z
      · exact .inr b
      simp [single,a,b] at zero
    apply List.mem_append_right
    refine (z.slots.select k).mpr ⟨hk,pos,?_⟩
    intro no
    have rhs := (whole (d.cut k hk) he).symm.trans inside
    rcases mem with m|m
    · exact (ParityTight.zero _).mp no _ (by simp only [List.mem_append] at m ⊢; grind) inside
    · exact (ParityTight.zero _).mp no _ (by simp only [List.mem_append] at m ⊢; grind) rhs

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  (d : Shape z) (c : Covers z)

include d c in
omit [OrderedAdd Q] in
theorem stable (i j : Nat) :
    sep z.dual.S z.dual.q z.dual.cs i j = sep z.dual.S z.dual.q (z.old++z.new) i j := by
  refine pruning d.nd (unique z) (stored z) ?_
  intro k hk off
  have nn := z.dual.nonneg k hk
  have non : ¬ 0 < z.dual.q k := fun p => off (c k hk p)
  grind

omit [OrderedAdd Q] in
def cleanDual (d : Shape z) (c : Covers z) :
    ParityTight.Dual z.graph
      (ParityNonzero.edge z.M (B++(z.D++z.U)) (z.N++(z.E++z.W))) Nat Q where
  h := z.dual.h
  S := z.dual.S
  q := z.dual.q
  cs := z.old++z.new
  nonneg := fun k hk => z.dual.nonneg k (stored z hk)
  feasible := fun x y e => by rw [←stable z d c]; exact z.dual.feasible x y e
  edge := fun x y => by rw [←stable z d c]; exact z.dual.edge x y
  pos := fun f => by
    rw [z.dual.pos]
    exact ⟨fun ⟨k,hk,p,v⟩ => ⟨k,c k hk p,p,v⟩,fun ⟨k,hk,p,v⟩ => ⟨k,stored z hk,p,v⟩⟩

omit [OrderedAdd Q] in
def clean (d : Shape z) (c : Covers z) : Collision u B B' Q :=
  { z with
    dual := cleanDual z d c
    slots := {
      labels := z.slots.labels
      rows := z.slots.rows
      cols := z.slots.cols
      lam := fun _ hi _ hj => z.slots.lam _ (stored z hi) _ (stored z hj)
      ports := fun k hk => ⟨hk,(z.slots.ports k hk).same,fun j hj =>
        (z.slots.ports k hk).other j (stored z hj)⟩
      oldOrder := z.slots.oldOrder
      newOrder := z.slots.newOrder
      missed := z.slots.missed
      select := fun k => by
        refine ⟨fun hk => ⟨List.mem_append_right _ hk,((z.slots.select k).mp hk).2⟩,
          fun ⟨hk,r⟩ => (z.slots.select k).mpr ⟨stored z hk,r⟩⟩
      bt2 := z.slots.bt2
      df3 := fun k hk => (stable z d c _ _).symm.trans (z.slots.df3 _ hk)
    }
    found := by
      have eq : ParitySenderScan.check (cleanDual z d c) = ParitySenderScan.check z.dual := by
        funext p
        simp only [ParitySenderScan.check,cleanDual,stable z d c]
        congr 1
      rw [ParitySenderScan.find,eq]
      exact z.found }

#print axioms whole
#print axioms permutation
#print axioms pruning
#print axioms stored
#print axioms unique
#print axioms cover
#print axioms stable
end ParityInvariantCuts
