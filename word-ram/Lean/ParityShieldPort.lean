import ParityNest
import ParityShieldCarry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Derive the old boundary zero test from port height digits. -/
namespace ParityShieldPort
open Lean.Grind ParityRoute ParityNest ParityBud ParityPeelPass ParityPeelMixed
  ParityShieldCarry
variable {V F P K L : Type} [Field F] [IntModule P]
  {S : K → V → Bool} {q : K → P} {cs : List K}
  {b y : V} {ls : List L} {area : L → Prop} {ports : V → Prop}
  {value : P → Int} {h : V → P}

def depth (S : K → V → Bool) (q : K → P) : List K → V → P
  | [], _ => 0
  | k::ks,x => (if S k x then q k else 0) + depth S q ks x

theorem diff (sub : ∀ k ∈ cs, S k b = true → S k y = true) :
    sep S q cs b y = depth S q cs y - depth S q cs b := by
  induction cs with
  | nil => simp [sep,depth]; grind
  | cons k ks ih =>
    rw [sep,depth,depth,ih (fun l hl => sub l (List.mem_cons_of_mem _ hl))]
    have := sub k List.mem_cons_self
    cases hb : S k b <;> cases hy : S k y <;> simp [hb,hy] at * <;> grind

def alt (S : K → V → Bool) (q : K → P) (cs : List K) (h : V → P)
    (b : V) (value : P → Int) (x : V) :=
  value (h x - depth S q cs x + depth S q cs b)

theorem zero_code (ls : List L) : code (fun _ => 0) ls = 0 := by
  induction ls with
  | nil => rfl
  | cons i is ih => simp [code,ih]

theorem separated (cancel : ∀ x y, x+y = 0 → value x + value y = 0)
    (o : Outlet ls (alt S q cs h b value) area b ports)
    (hy : ports y) (sub : ∀ k ∈ cs, S k b = true → S k y = true) :
    sep S q cs b y ≠ h b + h y := by
  intro eq
  rw [diff sub] at eq
  have hz : alt S q cs h b value b + alt S q cs h b value y = 0 := by
    apply cancel
    grind
  obtain ⟨i,hi,hn⟩ := o.nonzero y hy
  rw [o.sum y hy] at hz
  exact hn (same_digit (g:=fun _ => 0) hi (o.size y hy) (fun _ => by simp)
    (by rw [hz,zero_code]; rfl) (zero_shift ls i))

def bud (p : Gate V) := if p.tipRow then p.col else p.row

theorem guard {p : Gate V} {X C : List V} {M : V → V → F}
    (cancel : ∀ x y, x+y = 0 → value x + value y = 0)
    (o : Outlet ls (alt S q cs h (bud p) value) area (bud p) ports)
    (sub : ∀ y, ports y → ∀ k ∈ cs, S k (bud p) = true → S k y = true)
    (r : p.tipRow = true → ∀ i ∈ X, useR p i → ∀ j ∈ C, ¬inside p j → M i j ≠ 0 → ports i)
    (c : p.tipRow = false → ∀ j ∈ C, useC p j → ∀ i ∈ X, ¬inside p i → M i j ≠ 0 → ports j) :
    Guard M X C (sep S q cs) h p := by
  constructor
  · intro t i hi ui eq j hj out
    apply Classical.byContradiction
    intro ne
    have a := r t i hi ui j hj out ne
    apply separated cancel o a (sub i a)
    rw [ParityTight.sep_symm]
    simp only [bud,t,if_true]
    grind
  · intro t j hj uj eq i hi out
    apply Classical.byContradiction
    intro ne
    have a := c t j hj uj i hi out ne
    apply separated cancel o a (sub j a)
    simpa [bud,t] using eq

/-- In an already normalized board, only genuine exterior neighbors other
than the bud need to be covered by the port theorem. -/
theorem normalized {p : Gate V} {X C : List V} {M : V → V → F}
    (full : Full M p)
    (cancel : ∀ x y, x+y = 0 → value x + value y = 0)
    (o : Outlet ls (alt S q cs h (bud p) value) area (bud p) ports)
    (sub : ∀ y, ports y → ∀ k ∈ cs, S k (bud p) = true → S k y = true)
    (r : p.tipRow = true → ∀ i ∈ X, useR p i → ∀ j ∈ C, ¬inside p j → j ≠ p.col →
      M i j ≠ 0 → ports i)
    (c : p.tipRow = false → ∀ j ∈ C, useC p j → ∀ i ∈ X, ¬inside p i → i ≠ p.row →
      M i j ≠ 0 → ports j) :
    Guard M X C (sep S q cs) h p := by
  refine guard cancel o sub ?_ ?_
  · intro t i hi u j hj out e
    apply r t i hi u j hj out _ e
    intro eq
    subst j
    exact e (full.2.2 _ u.1 u.2)
  · intro t j hj u i hi out e
    apply c t j hj u i hi out _ e
    intro eq
    subst i
    exact e (full.2.1 _ u.1 u.2)

#print axioms diff
#print axioms zero_code
#print axioms separated
#print axioms guard
#print axioms normalized
end ParityShieldPort
