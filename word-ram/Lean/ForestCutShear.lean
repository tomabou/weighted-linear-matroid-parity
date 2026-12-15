import ForestDirect

/-!
# Full cut-price feasibility of the two direct projections

No bare-donor hypothesis is needed: the donor membership vector need
only be componentwise below the receiving vector. For every positive
cut crossed from outside to inside, the entire tight submatrix on
its interior is unchanged, not just the chosen witness edges.
-/
namespace ForestLine.CutShear
open Lean.Grind ParityBud ParityShieldPort ParityProjection ParityGuard ParityProgressWitness
variable {V K F Q : Type} [IntModule Q] [LE Q] [LT Q] [Std.IsLinearOrder Q]
  [Std.LawfulOrderLT Q] [OrderedAdd Q] {S : K → V → Bool} {q : K → Q}
  {p : V → Q} {cs : List K} {i j d y : V} {k : K}

theorem triangle (nn : ∀ k ∈ cs, 0 ≤ q k) (i d y : V) :
    sep S q cs i y ≤ sep S q cs i d + sep S q cs d y := by
  induction cs with
  | nil => simp only [sep]; grind
  | cons k ks ih =>
    have h := ih (fun j hj => nn j (List.mem_cons_of_mem _ hj))
    have n := nn k List.mem_cons_self
    rw [sep,sep,sep]
    cases a : S k i <;> cases b : S k d <;> cases c : S k y <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> grind

theorem strict (nn : ∀ k ∈ cs, 0 ≤ q k) (m : k ∈ cs) (pos : 0 < q k)
    (same : S k i = S k y) (diff : S k d ≠ S k y) :
    sep S q cs i y < sep S q cs i d + sep S q cs d y := by
  induction cs with
  | nil => contradiction
  | cons l ls ih =>
    have rest : ∀ j ∈ ls, 0 ≤ q j := fun j hj => nn j (List.mem_cons_of_mem _ hj)
    rw [sep,sep,sep]
    rcases List.mem_cons.mp m with rfl|u
    · have h := triangle (S:=S) rest i d y
      rw [same,ite_eq_left rfl,ite_eq_right (Ne.symm diff),ite_eq_right diff]
      grind
    have h := ih rest u
    have n := nn l List.mem_cons_self
    cases a : S l i <;> cases b : S l d <;> cases c : S l y <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> grind

structure Prices (S : K → V → Bool) (q : K → Q) (cs : List K) (p : V → Q) (d y : V)
    : Prop where
  nonneg : ∀ k ∈ cs, 0 ≤ q k
  nested : ∀ k ∈ cs, S k d = true → S k y = true
  higher : height S cs p q d ≤ height S cs p q y

namespace Prices
variable (a : Prices S q cs p d y)
include a

theorem across : sep S q cs d y ≤ p y - p d := by
  rw [ParityShieldPort.diff a.nested]
  have h := a.higher
  unfold height at h
  grind

theorem transfer (f : sep S q cs i d ≤ p i + p d) :
    sep S q cs i y ≤ p i + p y := by
  have x := triangle (S:=S) a.nonneg i d y
  have y := a.across
  grind

theorem internal (f : sep S q cs i d ≤ p i + p d)
    (m : k ∈ cs) (pos : 0 < q k) (same : S k i = S k y) (diff : S k d ≠ S k y) :
    sep S q cs i y < p i + p y := by
  have x := strict a.nonneg m pos same diff
  have y := a.across
  grind

end Prices

variable [Field F] [DecidableEq V] {e : Op V} {M : V → V → F}

def Feasible (S : K → V → Bool) (q : K → Q) (cs : List K) (p : V → Q) (M : V → V → F) :=
  ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ p i + p j

theorem shifted (chg : perform M e i j ≠ M i j) :
    (j = e.y ∧ M i e.d ≠ 0) ∨ (i = e.y ∧ M e.d j ≠ 0) := by
  rw [perform] at chg
  split at chg
  · exact .inr (donor (turn M) e (i:=j) (j:=i) chg)
  exact .inl (donor _ _ chg)

namespace Prices
variable (a : Prices S q cs p e.d e.y) (df : Feasible S q cs p M)
include a df

theorem preserved : Feasible S q cs p (perform M e) := by
  intro i j nz
  by_cases eq : perform M e i j = M i j
  · exact df _ _ (eq ▸ nz)
  rcases shifted eq with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact a.transfer (df _ _ m)
  have h := df _ _ m
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm] at h ⊢
  exact a.transfer h

theorem strictChange (m : k ∈ cs) (pos : 0 < q k) (diff : S k e.d ≠ S k e.y)
    (eq : S k i = S k j) (chg : perform M e i j ≠ M i j) :
    sep S q cs i j < p i + p j := by
  rcases shifted chg with ⟨rfl,nz⟩|⟨rfl,nz⟩
  · exact a.internal (df _ _ nz) m pos eq diff
  have h := df _ _ nz
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm] at h ⊢
  exact a.internal h m pos eq.symm diff

theorem tightSame (m : k ∈ cs) (pos : 0 < q k) (diff : S k e.d ≠ S k e.y)
    (eq : S k i = S k j) (tie : sep S q cs i j = p i + p j) :
    perform M e i j = M i j := by
  apply Classical.byContradiction; intro n
  have lt := strictChange a df m pos diff eq n
  rw [tie] at lt
  grind only

#print axioms triangle
#print axioms strict
#print axioms across
#print axioms transfer
#print axioms internal
#print axioms shifted
#print axioms preserved
#print axioms strictChange
#print axioms tightSame
end Prices
end ForestLine.CutShear

