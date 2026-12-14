import ParityExplore
import ParityForecast

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fuel for a scan between two consecutive outer price changes. No
counter is supplied by the transition. Block names can even change. -/
namespace ParityFrontier
open Lean.Grind ParityExplore ParityGuard ParityForecast ParityCode ParityPad ParityLayout
  ParityCollision ParityBud
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
    {u : Input F P} {p q : Panel F Q} {A : List Nat} {x y : Nat}

def reached (p : Panel F Q) (x : Nat) : Bool :=
  p.pts.any (fun z => decide (p.g.role z = .plus ∧ p.g.block z = p.g.block x))
def representative (p : Panel F Q) (A : List Nat) (x : Nat) :=
  A.all (fun z => decide (p.g.block z = p.g.block x → x ≤ z))
def heads (p : Panel F Q) (A : List Nat) := A.filter (representative p A)
def waiting (p : Panel F Q) (A : List Nat) := A.filter (fun z => !(reached p z))
def work (p : Panel F Q) (A : List Nat) := (heads p A).length + (waiting p A).length

structure Coarser (A : List Nat) (p q : Panel F Q) : Prop where
  group : ∀ i ∈ A, ∀ j ∈ A, p.g.block i = p.g.block j → q.g.block i = q.g.block j
  keep : ∀ i ∈ A, reached p i → reached q i

structure Merge (A : List Nat) (p q : Panel F Q) (x y : Nat) : Prop extends Coarser A p q where
  joined : ∃ i ∈ A, ∃ j ∈ A, p.g.block i = p.g.block x ∧ p.g.block j = p.g.block y ∧
    q.g.block i = q.g.block j

structure Grow (A : List Nat) (p q : Panel F Q) (y : Nat) : Prop extends Coarser A p q where
  mark : ∃ i ∈ A, p.g.block i = p.g.block y ∧ reached p i = false ∧ reached q i = true

theorem bounded (u : Input F P) (p : Panel F Q) :
    work p (ends (lines u)) ≤ 4 * (lines u).length := by
  have a : (heads p (ends (lines u))).length ≤ (ends (lines u)).length :=
    List.length_filter_le _ _
  have b : (waiting p (ends (lines u))).length ≤ (ends (lines u)).length :=
    List.length_filter_le _ _
  have := ends_len (lines u)
  unfold work
  omega

theorem head_iff : x ∈ heads p A ↔
    x ∈ A ∧ ∀ i ∈ A, p.g.block i = p.g.block x → x ≤ i := by
  simp [heads,representative]
  grind

theorem minimum (p : Panel F Q) (a : x ∈ A) :
    ∃ i ∈ heads p A, p.g.block i = p.g.block x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∀ i ∈ A, p.g.block i = p.g.block x → x ≤ i
    · exact ⟨_,head_iff.mpr ⟨a,h⟩,rfl⟩
    apply Classical.byContradiction
    intro no
    apply h
    intro i hi e
    by_cases l : x ≤ i
    · exact l
    obtain ⟨z,hz,hz'⟩ := ih i (by omega) hi
    exact False.elim (no ⟨_,hz,hz'.trans e⟩)

theorem subset (c : Coarser A p q) :
    heads q A ⊆ heads p A ∧ waiting q A ⊆ waiting p A := by
  constructor
  · intro i hi
    obtain ⟨a,b⟩ := head_iff.mp hi
    exact head_iff.mpr ⟨a,fun j hj e => b j hj (c.group j hj i a e)⟩
  · intro i hi
    simp only [waiting,List.mem_filter,Bool.not_eq_true'] at hi ⊢
    have := c.keep i hi.1
    grind

theorem strict {R S : List Nat} (nd : R.Nodup) (sub : R ⊆ S) (lost : ∃ z ∈ S, z ∉ R) :
    R.length < S.length := by
  obtain ⟨x,hx,n⟩ := lost
  exact distinct_cost (List.nodup_cons.mpr ⟨n,nd⟩)
    (fun i hi => by rcases List.mem_cons.mp hi with rfl|h;exact hx;exact sub h)

theorem merge (nd : A.Nodup) (c : Merge A p q x y) (out : Outside p.g x y) :
    work q A < work p A := by
  obtain ⟨sub,sub'⟩ := subset c.toCoarser
  obtain ⟨i,hi,j,hj,l,r,eq⟩ := c.joined
  obtain ⟨a,ha,e⟩ := minimum p hi
  obtain ⟨b,hb,f⟩ := minimum p hj
  have d : q.g.block a = q.g.block b :=
    (c.group _ (head_iff.mp ha).1 _ hi e).trans
      (eq.trans (c.group _ hj _ (head_iff.mp hb).1 f.symm))
  have drop : ∃ z ∈ heads p A, z ∉ heads q A := by
    by_cases h : a ∈ heads q A
    · refine ⟨b,hb,fun k => ?_⟩
      have g := (head_iff.mp h).2 _ (head_iff.mp hb).1 d.symm
      have g' := (head_iff.mp k).2 _ (head_iff.mp ha).1 d
      rw [show a=b by omega] at e
      exact out ((e.trans l).symm.trans (f.trans r))
    exact ⟨a,ha,h⟩
  have a' : (heads q A).length < (heads p A).length := strict (nd.filter _) sub drop
  have b' : (waiting q A).length ≤ (waiting p A).length :=
    distinct_cost (nd.filter _) (fun _ h => sub' h)
  unfold work
  omega

theorem grow (nd : A.Nodup) (c : Grow A p q y) : work q A < work p A := by
  obtain ⟨sub,sub'⟩ := subset c.toCoarser
  obtain ⟨i,hi,_,l,r⟩ := c.mark
  have drop : ∃ z ∈ waiting p A, z ∉ waiting q A := ⟨i,by simp [waiting,hi,l],by simp [waiting,r]⟩
  have b' : (waiting q A).length < (waiting p A).length := strict (nd.filter _) sub' drop
  have a' : (heads q A).length ≤ (heads p A).length :=
    distinct_cost (nd.filter _) (fun _ h => sub h)
  unfold work
  omega

#print axioms bounded
#print axioms head_iff
#print axioms minimum
#print axioms subset
#print axioms strict
#print axioms merge
#print axioms grow
end ParityFrontier
