import ParityRoute

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Heights of the two sides of a chain of children

Read one branch forward and the other backwards, exterior parent to the
same exterior parent. Every child has a through support. Each possible
port at one end has its own local support, possibly different. No global
injectivity or property of the new blossom is assumed.
-/
namespace ParityChain
open ParityRoute
variable {V L : Type}

/-- slot numbers run from 0 to last. left means the port is reached by
using a prefix starting at the left. The actual entrance on the left
is reached along a suffix, and conversely for the entrance on the right. -/
structure Chain (E : V → Prop) (a b : V) (L : Type) where
  last : Nat
  ls : List L
  owner : L → Nat
  idx : V → Nat
  left : V → Bool
  locked : last = 0 → (∀ y, E y → left y = false → y = a) ∨
      (∀ y, E y → left y = true → y = b)
  core : L → Int
  part : V → L → Int
  size : small core
  localSize : ∀ y, E y → small (part y)
  location : ∀ i ∈ ls, owner i ≤ last
  used : ∀ j, j ≤ last → ∃ i ∈ ls, owner i = j ∧ core i ≠ 0
  terminal : ∀ y, E y → ∃ i ∈ ls, owner i = idx y ∧ part y i ≠ 0
  child : ∀ y z, E y → E z → idx y = idx z → left y = left z →
    (∀ i ∈ ls, owner i = idx y → part y i = part z i) → y = z
  valid : ∀ y, E y → idx y ≤ last
  first : E a ∧ idx a = 0 ∧ left a = false
  final : E b ∧ idx b = last ∧ left b = true

variable {E : V → Prop} {a b y z : V} (c : Chain E a b L)

def cover (y : V) (j : Nat) :=
  if c.left y then j ≤ c.idx y else c.idx y ≤ j

def digitsAt (y : V) (i : L) : Int :=
  if c.owner i = c.idx y then c.part y i
  else if (if c.left y then c.owner i < c.idx y else c.idx y < c.owner i) then
    c.core i else 0

theorem small_at (hy : E y) : small (digitsAt c y) := by
  intro i
  unfold digitsAt
  have := c.localSize y hy i
  have := c.size i
  grind

theorem footprint (hy : E y) {j : Nat} (hj : j ≤ c.last) :
    cover c y j ↔ ∃ i ∈ c.ls, c.owner i = j ∧ digitsAt c y i ≠ 0 := by
  by_cases he : j = c.idx y
  · subst j
    obtain ⟨i,hi,hj,hk⟩ := c.terminal y hy
    exact iff_of_true (by simp [cover]) ⟨i,hi,hj,by simp [digitsAt,hj,hk]⟩
  constructor
  · intro h
    obtain ⟨i,hi,ho,hc⟩ := c.used j hj
    refine ⟨i,hi,ho,?_⟩
    cases hf : c.left y <;> simp [cover,hf,digitsAt,ho,he,hc] at h ⊢ <;> omega
  · rintro ⟨i,_,ho,hc⟩
    cases hf : c.left y <;> simp [cover,hf,digitsAt,ho,he] at hc ⊢ <;> omega

def same (y z : V) := ∀ i ∈ c.ls, digitsAt c y i = digitsAt c z i

theorem covers_same (hy : E y) (hz : E z) (eq : same c y z) {j : Nat} (hj : j ≤ c.last) :
    cover c y j ↔ cover c z j := by
  rw [footprint c hy hj,footprint c hz hj]
  constructor
  · rintro ⟨i,hi,hj,hk⟩
    exact ⟨i,hi,hj,(eq i hi) ▸ hk⟩
  · rintro ⟨i,hi,hj,hk⟩
    exact ⟨i,hi,hj,(eq i hi).symm ▸ hk⟩

theorem parallel (hy : E y) (hz : E z) (eq : same c y z)
    (dir : c.left y = c.left z) : y = z := by
  have v := covers_same c hy hz eq (c.valid y hy)
  have u := covers_same c hy hz eq (c.valid z hz)
  have idx : c.idx y = c.idx z := by
    cases he : c.left z <;> simp only [cover,dir,he,Bool.false_eq_true,↓reduceIte] at v u <;> omega
  refine c.child y z hy hz idx dir ?_
  intro i hi ho
  simpa [digitsAt,ho,idx] using eq i hi

def piece (y : V) (i : L) := if c.owner i = c.idx y then c.part y i else 0
def through (j : Nat) (i : L) := if c.owner i = j then c.core i else 0
def upto (j : Nat) (i : L) := if c.owner i < j then c.core i else 0

/-- Prices in this lemma are only the doubled perturbation coordinates.
The signed value at an internal cut is the value on the exit on its left,
and the negative of the value on the entry on its right. -/
structure Walk (h : V → Int) (root finish : Int) where
  edge : Nat → Int
  beginAt : edge 0 = root
  endAt : edge (c.last+1) = -finish
  pass : ∀ j, j ≤ c.last → edge (j+1) = edge j + code (through c j) c.ls
  read : ∀ y, E y → h y =
    (if c.left y then edge (c.idx y) else -edge (c.idx y + 1)) + code (piece c y) c.ls

abbrev Prices (h : V → Int) (root : Int) := Walk c h root root

theorem code_add (ls : List L) (f g h : L → Int)
    (rel : ∀ i ∈ ls, f i = g i + h i) : code f ls = code g ls + code h ls := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    have t := ih (fun j hj => rel j (List.mem_cons_of_mem _ hj))
    simp only [code,rel i List.mem_cons_self,t]
    omega

theorem code_zero (ls : List L) (f : L → Int)
    (rel : ∀ i ∈ ls, f i = 0) : code f ls = 0 := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    rw [code,rel i List.mem_cons_self,ih (fun j hj => rel j (List.mem_cons_of_mem _ hj))]
    rfl

variable {h : V → Int} {root : Int}
section OpenWalk
variable {finish : Int} (p : Walk c h root finish)
include p

theorem cut (j : Nat) (hj : j ≤ c.last+1) : p.edge j = root + code (upto c j) c.ls := by
  induction j with
  | zero =>
    rw [p.beginAt,code_zero _ _ (by simp [upto])]
    omega
  | succ j ih =>
    rw [p.pass j (by omega),ih (by omega)]
    have t := code_add c.ls (upto c (j+1)) (upto c j) (through c j)
      (by intro i _; unfold upto through; grind)
    omega

theorem height_from (hy : E y) : h y = (if c.left y then root else finish) + code (digitsAt c y) c.ls := by
  have hi := c.valid y hy
  rw [p.read y hy]
  cases hf : c.left y with
  | true =>
    have t := code_add c.ls (digitsAt c y) (upto c (c.idx y)) (piece c y)
      (by intro i _; unfold digitsAt upto piece; rw [hf]; grind)
    simp only [if_true]
    rw [cut c p _ (by omega)]
    omega
  | false =>
    let after := fun i => if c.idx y < c.owner i then c.core i else 0
    have s := code_add c.ls (upto c (c.last+1)) (upto c (c.idx y+1)) after (by
      intro i hi
      have := c.location i hi
      unfold upto after
      grind)
    have t := code_add c.ls (digitsAt c y) after (piece c y)
      (by intro i _; unfold digitsAt after piece; rw [hf]; grind)
    have e := cut c p (c.last+1) (Nat.le_refl _)
    rw [p.endAt] at e
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [cut c p _ (by omega)]
    omega

end OpenWalk

variable (p : Prices c h root)
include p
theorem height (hy : E y) : h y = root + code (digitsAt c y) c.ls := by
  simpa only [ite_self] using height_from c p hy

theorem equal_digits (hy : E y) (hz : E z) (eq : h y = h z) : same c y z := by
  have t := height c p hy
  have u := height c p hz
  intro i hi
  exact same_digit hi (small_at c hy) (small_at c hz) (by omega) (zero_shift c.ls i)

theorem two_only (hy : E y) (eq : h y = h a) (tie : h a = h b) : y = a ∨ y = b := by
  cases hf : c.left y with
  | false => exact .inl (parallel c hy c.first.1 (equal_digits c p hy c.first.1 eq)
      (hf.trans c.first.2.2.symm))
  | true => exact .inr (parallel c hy c.final.1 (equal_digits c p hy c.final.1 (eq.trans tie))
      (hf.trans c.final.2.2.symm))

theorem ends (hy : E y) (hz : E z) (eq : h y = h z) (f : c.left y = false)
    (g : c.left z = true) (tie : h a = h b) : y = a ∧ z = b := by
  by_cases one : c.last = 0
  · rcases c.locked one with ha|hb
    · have ya := ha y hy f
      rw [ya] at eq
      exact ⟨ya,parallel c hz c.final.1 (equal_digits c p hz c.final.1 (eq.symm.trans tie))
        (g.trans c.final.2.2.symm)⟩
    · have zb := hb z hz g
      rw [zb] at eq
      exact ⟨parallel c hy c.first.1 (equal_digits c p hy c.first.1 (eq.trans tie.symm))
        (f.trans c.first.2.2.symm),zb⟩
  have d := equal_digits c p hy hz eq
  have first := covers_same c hy hz d (Nat.zero_le _)
  have last := covers_same c hy hz d (Nat.le_refl _)
  have iy : c.idx y = 0 := by simp [cover,f,g] at first; exact first
  have iz : c.idx z = c.last := by
    simp [cover,f,g] at last
    have := c.valid z hz
    omega
  have dz := equal_digits c p c.first.1 c.final.1 tie
  have hya : same c y a := by
    intro i hi
    by_cases ho : c.owner i = 0
    · rw [d i hi,dz i hi]
      simp [digitsAt,g,c.final.2.2,iz,c.final.2.1,ho, Ne.symm one]
    · simp only [digitsAt,f,iy,c.first.2.2,c.first.2.1,if_neg ho]
  have ea := parallel c hy c.first.1 hya (f.trans c.first.2.2.symm)
  subst y
  exact ⟨rfl,parallel c hz c.final.1 (equal_digits c p hz c.final.1 (eq.symm.trans tie))
    (g.trans c.final.2.2.symm)⟩

theorem distinct (hy : E y) (hz : E z) (eq : h y = h z) (tie : h a = h b)
    {g : V} (pick : g = a ∨ g = b) (ny : y ≠ g) (nz : z ≠ g) : y = z := by
  by_cases e : c.left y = c.left z
  · exact parallel c hy hz (equal_digits c p hy hz eq) e
  cases hf : c.left y <;> cases hg : c.left z <;> try grind
  · obtain ⟨hy,hz⟩ := ends c p hy hz eq hf hg tie
    grind
  · obtain ⟨hz,hy⟩ := ends c p hz hy eq.symm hg hf tie
    grind

#print axioms small_at
#print axioms footprint
#print axioms covers_same
#print axioms parallel
#print axioms code_add
#print axioms code_zero
#print axioms cut
#print axioms height_from
#print axioms height
#print axioms equal_digits
#print axioms two_only
#print axioms ends
#print axioms distinct
end ParityChain
