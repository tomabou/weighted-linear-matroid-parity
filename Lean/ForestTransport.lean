import ForestAfter

/-!
From a rooted *local* path description to the global sender hypotheses.

There are no path signatures, global digit bounds, global height equation,
zero-off-subtree conditions, or sum-uniqueness assumptions in Forest. The
path digits are constructed by recursion over a topological numbering.
An unmarked unit is allowed for the unique root of an internal search.

This is a proof about a current forest, not a proof that every reached
matrix produces a forest satisfying the local conditions.
-/
namespace ForestTransport
open Lean.Grind ParityPrice ParityCode ParityPriceRead
variable {V K D P : Type}

structure Forest (V K D : Type) where
  unit : V → K
  rank : K → Nat
  parent : K → Option V
  root : ∀ k, parent k = none → rank k = 0
  prior : ∀ k r, parent k = some r → rank (unit r) < rank k
  owns : K → D → Prop
  apart : ∀ k l i, owns k i → owns l i → k = l
  ls : List D
  part : V → D → Int
  used : ∀ x i, part x i ≠ 0 → owns (unit x) i ∧ i ∈ ls
  small : ∀ x, ParityRoute.small (part x)
  separate : ∀ x y, unit x = unit y → (∀ i, part x i = part y i) → x = y
  empty : ∀ x, (∀ i, part x i = 0) →
    parent (unit x) = none ∧ ∀ y, parent (unit y) = none → unit y = unit x
  agree : ∀ x y, unit x = unit y → 0 < rank (unit x) →
    ∀ i, part x i ≠ 0 → part y i ≠ 0 → part x i = part y i

namespace Forest
variable (s : Forest V K D)

/-- The slot of each local digit belongs to a single unit. -/
theorem foreign {x : V} {i : D} (h : ¬s.owns (s.unit x) i) : s.part x i = 0 := by
  exact Classical.byContradiction (fun ne => h (s.used x i ne).1)

def digit (x : V) (i : D) : Int :=
  match _hp : s.parent (s.unit x) with
  | none => s.part x i
  | some r => s.part x i + digit r i
termination_by s.rank (s.unit x)
decreasing_by exact s.prior _ _ _hp

theorem atRoot {x : V} (hp : s.parent (s.unit x) = none) (i : D) :
    s.digit x i = s.part x i := by
  rw [digit]; split <;> grind

theorem atChild {x r : V} (hp : s.parent (s.unit x) = some r) (i : D) :
    s.digit x i = s.part x i + s.digit r i := by
  rw [digit]; split <;> grind

theorem along (Q : V → Prop) (base : ∀ x, s.parent (s.unit x) = none → Q x)
    (step : ∀ x r, s.parent (s.unit x) = some r → Q r → Q x) (x : V) : Q x := by
  suffices ∀ n y, s.rank (s.unit y) < n → Q y from this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro y hy
    cases hp : s.parent (s.unit y) with
    | none => exact base y hp
    | some r =>
      have := s.prior _ _ hp
      exact step y r hp (ih r (by omega))

theorem off (x : V) (k : K) (ne : s.unit x ≠ k)
    (le : s.rank (s.unit x) ≤ s.rank k) (i : D) (hi : s.owns k i) :
    s.digit x i = 0 := by
  suffices ∀ y, s.unit y ≠ k → s.rank (s.unit y) ≤ s.rank k → s.digit y i = 0 from
    this x ne le
  apply s.along
  · intro y hp hn _
    rw [s.atRoot hp]
    exact s.foreign (fun h => hn (s.apart _ _ i h hi))
  · intro y r hp ih hn hl
    have lt := s.prior _ _ hp
    have diff : s.unit r ≠ k := by intro h; rw [h] at lt; omega
    rw [s.atChild hp, ih diff (by omega), Int.add_zero]
    exact s.foreign (fun h => hn (s.apart _ _ i h hi))

theorem here (x : V) (i : D) (hi : s.owns (s.unit x) i) :
    s.digit x i = s.part x i := by
  cases hp : s.parent (s.unit x) with
  | none => exact s.atRoot hp i
  | some r =>
    have lt := s.prior _ _ hp
    have ne : s.unit r ≠ s.unit x := by intro h; rw [h] at lt; omega
    rw [s.atChild hp, s.off r _ ne (by omega) i hi, Int.add_zero]

theorem inheritDigit {x r : V} (hp : s.parent (s.unit x) = some r)
    {i : D} (hi : ¬s.owns (s.unit x) i) : s.digit x i = s.digit r i := by
  rw [s.atChild hp,s.foreign hi,Int.zero_add]

theorem bounded (x : V) : ParityRoute.small (s.digit x) := by
  refine s.along (fun y => ParityRoute.small (s.digit y)) ?_ ?_ x
  · intro y hp i
    rw [s.atRoot hp]; exact s.small y i
  · intro y r hp ih i
    by_cases hi : s.owns (s.unit y) i
    · rw [s.here y i hi]; exact s.small y i
    rw [s.inheritDigit hp hi]; exact ih i

theorem supported (x : V) (i : D) (hi : i ∉ s.ls) : s.digit x i = 0 := by
  have hz (y : V) : s.part y i = 0 :=
    Classical.byContradiction (fun ne => hi (s.used y i ne).2)
  refine s.along (fun y => s.digit y i = 0) ?_ ?_ x
  · intro y hp; rw [s.atRoot hp,hz]
  · intro y r hp ih; rw [s.atChild hp,ih,hz]; rfl

theorem isRoot (x : V) (h : s.rank (s.unit x) = 0) : s.parent (s.unit x) = none := by
  cases hp : s.parent (s.unit x) with
  | none => rfl
  | some r => have := s.prior _ _ hp; omega

def model : ForestSidon.Model V K D where
  unit := s.unit
  depth := s.rank
  digit := s.digit
  owns := s.owns
  off := s.off
  distinguish := by
    intro x y he same
    apply s.separate x y he
    intro i
    by_cases hi : s.owns (s.unit x) i
    · rw [←s.here x i hi,←s.here y i (he ▸ hi),same i hi]
    rw [s.foreign hi,s.foreign (x := y) (by rw [←he]; exact hi)]
  unmarked := by
    intro x hz
    have empty := s.empty x (by
      intro i
      by_cases hi : s.owns (s.unit x) i
      · rw [←s.here x i hi,hz i hi]
      exact s.foreign hi)
    exact ⟨s.root _ empty.1,fun y h => empty.2 y (s.isRoot y h)⟩

theorem signs {u v : V} (he : s.unit u = s.unit v) :
    ForestAfter.Agree s.model (s.unit u) u v := by
  intro pos i hi nu
  change s.digit u i ≠ 0 at nu
  change s.digit v i = 0 ∨ s.digit v i = s.digit u i
  change s.owns (s.unit u) i at hi
  rw [s.here u i hi] at nu
  rw [s.here u i hi,s.here v i (he ▸ hi)]
  by_cases hv : s.part v i = 0
  · exact .inl hv
  exact .inr (s.agree u v he pos i nu hv).symm

theorem boundary (H : K) (edge : V → V → Prop)
    (erased : ∀ r, s.parent H = some r →
      ∀ z, s.unit z = H → ¬edge z r ∧ ¬edge r z) :
    ForestAfter.Boundary s.model H edge := by
  cases hp : s.parent H with
  | none =>
    refine .source (s.root _ hp) ⟨fun _ _ => rfl,?_⟩
    intro z hz i hi
    change s.unit z = H at hz
    change s.digit z i = 0
    rw [s.atRoot (by rw [hz]; exact hp)]
    exact s.foreign (by rw [hz]; exact hi)
  | some r =>
    refine .normal r (s.prior _ _ hp) ?_ (erased r hp)
    intro z hz i hi
    change s.unit z = H at hz
    exact s.inheritDigit (by rw [hz]; exact hp) (by rw [hz]; exact hi)

variable [IntModule P] [LE P] {sc : Scalars P} {price : V → Lex P} {offset : P}

/-- A *local* equation per unit: no cumulative height or path is given. -/
def Step (sc : Scalars P) (price : V → Lex P) (offset : P) : Prop :=
  ∀ x, match s.parent (s.unit x) with
  | none => Enc sc (price x - ⟨0,offset⟩) (ParityRoute.code (s.part x) s.ls)
  | some r => Enc sc (price x - price r) (ParityRoute.code (s.part x) s.ls)

theorem encode (h : s.Step sc price offset) (x : V) :
    Enc sc (price x - ⟨0,offset⟩) (ParityRoute.code (s.digit x) s.ls) := by
  refine s.along (fun y =>
    Enc sc (price y - ⟨0,offset⟩) (ParityRoute.code (s.digit y) s.ls)) ?_ ?_ x
  · intro y hp
    have a := h y
    rw [hp] at a
    rw [show s.digit y = s.part y from funext (s.atRoot hp)]
    exact a
  · intro y r hp ih
    have a := h y
    rw [hp] at a
    rw [ParityChain.code_add _ _ (s.part y) (s.digit r) (fun i _ => s.atChild hp i)]
    have t := ParityPriceRead.add sc (x := price y - price r)
      (z := ParityRoute.code (s.part y) s.ls) a ih
    rw [show (price y - price r) + (price r - ⟨0,offset⟩) =
        price y - ⟨0,offset⟩ by grind] at t
    exact t

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def data (h : s.Step sc price offset) : ForestDigits.Data sc s.model.digit price where
  ls := s.ls
  root := offset
  bound := s.bounded
  support := s.supported
  height := fun x => (ForestDigits.shifted sc).mp (s.encode h x)

theorem unique (h : s.Step sc price offset) {a b c d : V}
    (left : s.unit a ≠ s.unit b) (right : s.unit c ≠ s.unit d)
    (eq : price a + price b = price c + price d) :
    a = c ∧ b = d ∨ a = d ∧ b = c :=
  ForestHeights.sidon s.model (s.data h) left right eq

theorem afterMerge (h : s.Step sc price offset) {edge : V → V → Prop} {x y u v : V}
    (he : s.unit u = s.unit v)
    (erased : ∀ r, s.parent (s.unit u) = some r →
      ∀ z, s.unit z = s.unit u → ¬edge z r ∧ ¬edge r z)
    (xy : s.unit x ≠ s.unit y) (eq : price x + price y = price u + price v) :
    ¬edge x y :=
  ForestAfter.noSecond s.model (s.data h) (s.boundary _ edge erased)
    (u := u) (v := v) rfl he.symm (s.signs he) xy eq

#print axioms foreign
#print axioms atRoot
#print axioms atChild
#print axioms along
#print axioms off
#print axioms here
#print axioms inheritDigit
#print axioms bounded
#print axioms supported
#print axioms isRoot
#print axioms signs
#print axioms boundary
#print axioms encode
#print axioms unique
#print axioms afterMerge
end Forest
end ForestTransport
