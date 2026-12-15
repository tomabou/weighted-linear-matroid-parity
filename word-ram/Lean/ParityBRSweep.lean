import ParityBRRoute
import ParityUnits

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Disjoint changing parts of two current parent chains
Two tight cross-edges between labeled senders have the same sum of
shifted secondary prices. A difference of two sender codes from either
arm is supported in its own region, even when both arms share ancestors.
-/
namespace ParityBRSweep
open ParityBR ParityBRPath ParityForest ParityGuard ParityRoute
variable {V K L P : Type} {g : Frame V K P}
  {G : Graph V} {f : ParityPD.Frame V}
  {X Y : List V} {i j x y : V} {S T : K → Prop}

structure Region (F : Forest g L) (X : List V) (S : K → Prop) where
  anchor : Option V
  contains : ∀ i ∈ X, g.role i = .plus → S (g.block i)
  closed : ∀ k, S k → F.prev k = anchor ∨ ∃ a, F.prev k = some a ∧ S (g.block a)

variable [DecidableEq K] (F : Forest g L)
def anchorDigit (a : Option V) (l : L) :=
  match a with
  | none => 0
  | some z => (paths F).coeff z l

theorem stable (n : Nat) (x : V) (hx : g.role x = .plus)
    (d : F.depth (g.block x) < n) (l : L) (hl : l ∈ F.ls) :
    read F n x l = (paths F).coeff x l := by
  apply same_digit hl (bounded F n x hx) ((paths F).bounded x hx) _ (zero_shift F.ls l)
  have h := (paths F).price x hx
  change code ((paths F).coeff x) F.ls = F.value (g.h x) at h
  rw [paid F n x hx d,h]; omega

theorem blocked (r : Region F X S) (l : L) (hl : l ∈ F.ls) (out : ¬S (F.owner l))
    (n : Nat) (x : V) (hx : g.role x = .plus) (whereX : S (g.block x))
    (hn : F.depth (g.block x) < n) :
    read F n x l = anchorDigit F r.anchor l := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have other : F.owner l ≠ g.block x := fun eq => out (eq.symm ▸ whereX)
    rw [ParityForest.read,if_neg other]
    rcases r.closed _ whereX with h|⟨a,h,here⟩
    · rw [← h,anchorDigit.eq_def]
      cases e : F.prev (g.block x) with
      | none => rfl
      | some a =>
        obtain ⟨ha,lt⟩ := F.parent x a hx e
        exact stable F n a ha (by omega) l hl
    · obtain ⟨ha,lt⟩ := F.parent x a hx h
      rw [h]
      exact ih a ha here (by omega)

theorem constant (r : Region F X S) (l : L) (hl : l ∈ F.ls) (out : ¬S (F.owner l))
    (ix : i ∈ X) (xx : x ∈ X) (hi : g.role i = .plus) (hx : g.role x = .plus) :
    (paths F).coeff i l = (paths F).coeff x l :=
  (blocked F r l hl out _ i hi (r.contains _ ix hi) (Nat.lt_succ_self _)).trans
    (blocked F r l hl out _ x hx (r.contains _ xx hx) (Nat.lt_succ_self _)).symm

theorem endpoint (hi : g.role i = .plus) (hx : g.role x = .plus)
    (eq : ∀ l ∈ F.ls, (paths F).coeff i l = (paths F).coeff x l)
    (le : F.depth (g.block x) ≤ F.depth (g.block i)) : g.block i = g.block x := by
  by_cases e : g.block i = g.block x
  · exact e
  rcases (paths F).endpoint i hi with ⟨l,hl,ho,hne⟩|⟨zero,only⟩
  · rw [eq l hl] at hne
    have lt := (paths F).ancestors x hx l hl hne (by rwa [ho])
    rw [ho] at lt
    exact False.elim (Nat.not_lt_of_ge le lt)
  · change F.depth (g.block i) = 0 at zero
    exact (only (g.block x) (show F.depth (g.block x) = 0 by omega)).symm

theorem identified (hi : g.role i = .plus) (hx : g.role x = .plus)
    (eq : ∀ l ∈ F.ls, (paths F).coeff i l = (paths F).coeff x l) : i = x := by
  apply (paths F).outlet i x hi hx _ (fun l hl _ => eq l hl)
  rcases Nat.le_total (F.depth (g.block x)) (F.depth (g.block i)) with le|le
  · exact endpoint F hi hx eq le
  · exact (endpoint F hx hi (fun l hl => (eq l hl).symm) le).symm

theorem pair (a : Region F X S) (b : Region F Y T)
    (dis : ∀ k, S k → ¬T k)
    (ix : i ∈ X) (xx : x ∈ X) (jy : j ∈ Y) (yy : y ∈ Y)
    (hi : g.role i = .plus) (hx : g.role x = .plus)
    (hj : g.role j = .plus) (hy : g.role y = .plus)
    (eq : F.value (g.h i) + F.value (g.h j) = F.value (g.h x) + F.value (g.h y)) :
    i = x ∧ j = y := by
  let p := paths F
  have val : ∀ z, g.role z = .plus → code (p.coeff z) F.ls = F.value (g.h z) := p.price
  have d : code (p.coeff i) F.ls - code (p.coeff x) F.ls =
      code (p.coeff y) F.ls - code (p.coeff j) F.ls := by
    rw [val _ hi,val _ hx,val _ hy,val _ hj]; omega
  have cut : ∀ l ∈ F.ls, p.coeff i l = p.coeff x l ∧ p.coeff j l = p.coeff y l := by
    intro l hl
    have rel := recover (p.bounded _ hi) (p.bounded _ hx) (p.bounded _ hy)
      (p.bounded _ hj) F.ls d l hl
    by_cases h : S (F.owner l)
    · have same : p.coeff j l = p.coeff y l := constant F b l hl (dis _ h) jy yy hj hy
      omega
    · have same : p.coeff i l = p.coeff x l := constant F a l hl h ix xx hi hx
      omega
  exact ⟨identified F hi hx (fun l hl => (cut l hl).1),
         identified F hj hy (fun l hl => (cut l hl).2)⟩

structure Bridge (F : Forest g L) (G : Graph V) (f : ParityPD.Frame V)
    (X Y : List V) (x y : V) : Prop where
  fromL : x ∈ X ∧ f.label x
  fromR : y ∈ Y ∧ f.label y
  edge : G.edge x y
  send : ∀ i ∈ X, ∀ j ∈ Y, f.label i → f.label j → G.edge i j →
    g.role i = .plus ∧ g.role j = .plus
  equal : ∀ i ∈ X, ∀ j ∈ Y, f.label i → f.label j → G.edge i j →
    F.value (g.h i) + F.value (g.h j) = F.value (g.h x) + F.value (g.h y)

variable (a : Region F X S) (b : Region F Y T)
  (dis : ∀ k, S k → ¬T k) (e : Bridge F G f X Y x y)
include a b dis e
theorem only (ix : i ∈ X) (jy : j ∈ Y) (li : f.label i) (lj : f.label j)
    (edge : G.edge i j) : i = x ∧ j = y := by
  obtain ⟨hi,hj⟩ := e.send _ ix _ jy li lj edge
  obtain ⟨hx,hy⟩ := e.send _ e.fromL.1 _ e.fromR.1 e.fromL.2 e.fromR.2 e.edge
  exact pair F a b dis ix e.fromL.1 jy e.fromR.1 hi hx hj hy (e.equal _ ix _ jy li lj edge)

theorem guards (order : f.rank x ≤ f.rank y) :
    Sweep G f X Y (f.rank x) ∧ Chosen G f Y x y := by
  constructor
  · intro i ix j jy li lj edge
    obtain ⟨rfl,rfl⟩ := only F a b dis e ix jy li lj edge
    exact ⟨Nat.le_refl _,order⟩
  · refine ⟨e.edge,?_⟩
    intro j jy lj edge
    rw [(only F a b dis e e.fromL.1 jy e.fromL.2 lj edge).2]
    exact Nat.le_refl _

#print axioms stable
#print axioms blocked
#print axioms constant
#print axioms endpoint
#print axioms identified
#print axioms pair
#print axioms only
#print axioms guards
end ParityBRSweep
