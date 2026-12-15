import ParitySelect
import ParityGateH
import ParityGateGeo
import ParityGateSum
import ParityFixDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Signed prices for the actual matrix fold, even when several new
gates use the same original matching edge. -/
namespace ParityCopyDual
open Lean.Grind ParityBR ParityBud ParityPeelPass ParityInstall ParityGateH
  ParityGateGeo ParityFixDual
variable {V K F P : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : K → V → Bool} {cs : List K} {q : K → P} {M : V → V → F} {h : V → P}
  {p : Gate V} {xs ys : List (Gate V)} {X Y : List V} {m : V → V} {a : Tags V}
  {G : Graph V} {E : V → V → Prop}

def Good (M : V → V → F) (X Y : List V) (Q : V → V → P) (h : V → P) :=
  ∀ i ∈ X, ∀ j ∈ Y, M i j ≠ 0 → Q i j ≤ h i + h j

structure Info (S : K → V → Bool) (q : K → P) (cs : List K) (h : V → P)
    (a : Tags V) (m : V → V) (p : Gate V) : Prop where
  geom : Geometry S cs p
  shape : Shape S cs p
  rule : Rule (sep S q cs) h a m p
  hx : p.mark (a.src p.row) = true
  hy : p.mark (m (a.src p.row)) = false
  edge : sep S q cs (a.src p.row) (m (a.src p.row)) = h (a.src p.row) + h (m (a.src p.row))

omit [DecidableEq V] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem flip (u : Info S q cs h a m p) : h p.row + h p.col = -sep S q cs p.row p.col := by
  have e := ParityGateGeo.split q u.geom u.shape u.hx u.hy
  have t := u.edge
  rw [u.rule.1,u.rule.2]; grind

theorem add (u : Info S q cs h a m p) (ix : a.src p.row ∈ X) (jy : m (a.src p.row) ∈ Y)
    (b : Good M X Y (sep S q cs) h) :
    Good (write a m M p) (p.col::X) (p.row::Y) (sep S q cs) h := by
  intro i hi j hj ne
  have t := u.edge
  by_cases r : i = p.col
  · subst i
    rw [write,if_pos rfl] at ne
    cases f : p.mark j with
    | true => simp [f] at ne
    | false =>
      rw [if_neg (by simp [f])] at ne
      have e := ParityGateGeo.right q u.geom u.shape u.hx u.hy f
      have v := b _ ix _ ((List.mem_cons.mp hj).resolve_left (by intro eq; rw [eq,p.mr] at f; contradiction)) ne
      rw [u.rule.2]; grind
  · have i' := (List.mem_cons.mp hi).resolve_left r
    rw [write,if_neg r] at ne
    by_cases c : j = p.row
    · subst j
      rw [if_pos rfl] at ne
      cases f : p.mark i with
      | false => simp [f] at ne
      | true =>
        rw [if_pos f] at ne
        have e := ParityGateGeo.left q u.geom u.shape u.hx u.hy f
        have v := b _ i' _ jy ne
        rw [u.rule.1]; grind
    · rw [if_neg c] at ne
      exact b _ i' _ ((List.mem_cons.mp hj).resolve_left c) ne

theorem all (info : ∀ p ∈ ys, Info S q cs h a m p)
    (used : ∀ p ∈ ys, a.src p.row ∈ X ∧ m (a.src p.row) ∈ Y)
    (good : Good M X Y (sep S q cs) h) :
    Good (build a m M ys) (X++ys.map Gate.col) (Y++ys.map Gate.row) (sep S q cs) h := by
  induction ys generalizing X Y M with
  | nil => simpa [build] using good
  | cons p ps ih =>
    have b := used p List.mem_cons_self
    have up := add (info p List.mem_cons_self) b.1 b.2 good
    have w := ih (fun _ hp => info _ (List.mem_cons_of_mem _ hp))
      (fun t ht => by obtain ⟨i,j⟩ := used t (List.mem_cons_of_mem _ ht); simp [i,j]) up
    intro i hi j hj
    exact w i (by simp only [List.mem_append,List.map_cons,List.mem_cons] at hi ⊢; grind)
      j (by simp only [List.mem_append,List.map_cons,List.mem_cons] at hj ⊢; grind)

def allowed (d : ParityTight.Dual G E K P) (h : V → P) (i j : V) :=
  sep d.S d.q d.cs i j ≤ h i + h j

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
def complete (d : ParityTight.Dual G E K P) (h : V → P) :
    ParityTight.Dual (⟨fun i j => allowed d h i j ∧ sep d.S d.q d.cs i j = h i+h j, G.pos⟩)
      (allowed d h) K P where
  h := h
  S := d.S
  q := d.q
  cs := d.cs
  nonneg := d.nonneg
  feasible := fun _ _ v => v
  edge := fun _ _ => Iff.rfl
  pos := d.pos

#print axioms flip
#print axioms add
#print axioms all
end ParityCopyDual
