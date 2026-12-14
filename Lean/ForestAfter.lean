import ForestHeights

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# A collision after the first contraction

Work in the forest immediately before a proposed second collision. The
old endpoints still have the old height sum, but in an ordinary contraction
they now belong to *one* unit. ForestSidon.sidon alone cannot be applied.
The statement quantifies over all later senders, not just the ones known
at the time of the first collision. Erasure of the parent entries is a
local hypothesis on the table at the time of the proposed collision.
-/
namespace ForestAfter
open Lean.Grind ParityCode ParityPrice

variable {V K D : Type} (m : ForestSidon.Model V K D) {x y u v r : V} {H : K}

/-- Separating one of the endpoints requires no signs or path data. -/
theorem depthBound (hu : m.unit u = H) (hv : m.unit v = H)
    (xy : m.unit x ≠ m.unit y)
    (eq : ∀ i, m.digit x i + m.digit y i = m.digit u i + m.digit v i)
    (le : m.depth (m.unit y) ≤ m.depth (m.unit x)) :
    m.depth (m.unit x) ≤ m.depth H := by
  apply Nat.le_of_not_gt
  intro deep
  have ne : H ≠ m.unit x := by
    intro he
    rw [he] at deep
    omega
  obtain ⟨i,hi,nz⟩ := ForestSidon.witness m xy le
  have e := eq i
  rw [m.off y _ xy.symm le i hi,
      m.off u _ (hu ▸ ne : m.unit u ≠ m.unit x) (by rw [hu]; omega) i hi,
      m.off v _ (hv ▸ ne : m.unit v ≠ m.unit x) (by rw [hv]; omega) i hi] at e
  omega

/-- A non-root location has a fixed sign and magnitude on each used
line. At a source no such agreement is needed, even on the source digit. -/
def Agree (H : K) (u v : V) : Prop :=
  0 < m.depth H → ∀ i, m.owns H i → m.digit u i ≠ 0 →
    m.digit v i = 0 ∨ m.digit v i = m.digit u i

/-- A disjoint pair forced strictly above the old unit cannot supply
the owned digit of an old endpoint. -/
theorem straddle (hu : m.unit u = H) (hv : m.unit v = H)
    (agree : Agree m H u v)
    (xy : m.unit x ≠ m.unit y)
    (eq : ∀ i, m.digit x i + m.digit y i = m.digit u i + m.digit v i) :
    (m.unit x = H ∧ m.unit y ≠ H ∧ m.depth (m.unit y) ≤ m.depth H) ∨
    (m.unit y = H ∧ m.unit x ≠ H ∧ m.depth (m.unit x) ≤ m.depth H) := by
  have both : m.depth (m.unit x) ≤ m.depth H ∧ m.depth (m.unit y) ≤ m.depth H := by
    rcases Nat.le_total (m.depth (m.unit y)) (m.depth (m.unit x)) with le|le
    · have h := depthBound m hu hv xy eq le
      omega
    have h := depthBound m hu hv xy.symm (fun i => (Int.add_comm _ _).trans (eq i)) le
    omega
  by_cases hx : m.unit x = H
  · exact .inl ⟨hx,fun h => xy (hx.trans h.symm),both.2⟩
  by_cases hy : m.unit y = H
  · exact .inr ⟨hy,hx,both.1⟩
  have pos : 0 < m.depth H := by
    apply Classical.byContradiction
    intro zero
    obtain ⟨i,hi,nz⟩ := ForestSidon.witness m xy (by omega)
    have e := eq i
    rw [m.off y _ xy.symm (by omega) i hi,
        m.off u _ (by rw [hu]; exact Ne.symm hx) (by rw [hu]; omega) i hi,
        m.off v _ (by rw [hv]; exact Ne.symm hx) (by rw [hv]; omega) i hi] at e
    omega
  have mark : ∃ i, m.owns H i ∧ m.digit u i ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    have z := (m.unmarked u (by
      rw [hu]
      exact fun i hi => Classical.byContradiction (fun nz => bad ⟨i,hi,nz⟩))).1
    rw [hu] at z
    omega
  obtain ⟨i,hi,nz⟩ := mark
  have e := eq i
  rw [m.off x _ hx both.1 i hi,m.off y _ hy both.2 i hi] at e
  have := agree pos i hi nz
  omega

/-- The common digits of the paths just before they enter the unit. -/
def Stem (H : K) (f : D → Int) : Prop :=
  (∀ i, m.owns H i → f i = 0) ∧
  ∀ z, m.unit z = H → ∀ i, ¬m.owns H i → m.digit z i = f i

theorem outside {f : D → Int} (stem : Stem m H f)
    (hu : m.unit u = H) (hv : m.unit v = H) (hx : m.unit x = H)
    (hy : m.unit y ≠ H) (le : m.depth (m.unit y) ≤ m.depth H)
    (eq : ∀ i, m.digit x i + m.digit y i = m.digit u i + m.digit v i) :
    ∀ i, m.digit y i = f i := by
  intro i
  by_cases hi : m.owns H i
  · exact (m.off y _ hy le i hi).trans (stem.1 i hi).symm
  have e := eq i
  rw [stem.2 u hu i hi,stem.2 v hv i hi,stem.2 x hx i hi] at e
  omega

/-- Local conditions in the later forest. A source has no parent.
For a normal unit only entries to its own parent need to be erased. -/
inductive Boundary (H : K) (edge : V → V → Prop) : Prop
  | source (root : m.depth H = 0) (base : Stem m H (fun _ => 0))
  | normal (parent : V) (pre : m.depth (m.unit parent) < m.depth H)
      (ext : ∀ z, m.unit z = H → ∀ i, ¬m.owns H i → m.digit z i = m.digit parent i)
      (erased : ∀ z, m.unit z = H → ¬edge z parent ∧ ¬edge parent z)

variable {edge : V → V → Prop}

theorem excluded (b : Boundary m H edge)
    (hu : m.unit u = H) (hv : m.unit v = H) (hx : m.unit x = H)
    (hy : m.unit y ≠ H) (le : m.depth (m.unit y) ≤ m.depth H)
    (eq : ∀ i, m.digit x i + m.digit y i = m.digit u i + m.digit v i) :
    ¬edge x y ∧ ¬edge y x := by
  cases b with
  | source root base =>
    have z := outside m base hu hv hx hy le eq
    have only := (m.unmarked y (fun i _ => z i)).2
    exact (hy ((only x (by rw [hx]; exact root)).symm.trans hx)).elim
  | normal parent pre ext erased =>
    have ne : m.unit parent ≠ H := by
      intro e
      rw [e] at pre
      omega
    have stem : Stem m H (m.digit parent) :=
      ⟨m.off parent H ne (by omega),ext⟩
    have e := ForestSidon.injective m (outside m stem hu hv hx hy le eq)
    rw [e]
    exact erased x hx

variable {P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {price : V → Lex P}
  (h : ForestDigits.Data sc m.digit price)
include h

/-- The usual collision. The two original ends now lie in the same unit. -/
theorem noSecond (b : Boundary m H edge) (hu : m.unit u = H) (hv : m.unit v = H)
    (agree : Agree m H u v)
    (xy : m.unit x ≠ m.unit y) (eq : price x + price y = price u + price v) :
    ¬edge x y := by
  have e := h.pair eq
  rcases straddle m hu hv agree xy e with ⟨hx,hy,le⟩|⟨hy,hx,le⟩
  · exact (excluded m b hu hv hx hy le e).1
  exact (excluded m b hu hv hy hx le (fun i => (Int.add_comm _ _).trans (e i))).2

/-- In the immediate case the first edge joined the unit to its parent. -/
theorem immediate (ur : m.unit u ≠ m.unit r) (erased : ¬edge u r ∧ ¬edge r u)
    (xy : m.unit x ≠ m.unit y) (eq : price x + price y = price u + price r) :
    ¬edge x y := by
  rcases ForestHeights.sidon m h xy ur eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact erased.1
  exact erased.2

/-- With no common shift, distinct units cannot collide. -/
theorem initial (hr : h.root = 0) (xy : m.unit x ≠ m.unit y) :
    price x + price y ≠ 0 := by
  intro zero
  have z : ParityRoute.code (fun _ : D => 0) h.ls = 0 := by
    generalize h.ls = ls
    induction ls with
    | nil => rfl
    | cons j js ih => simp [ParityRoute.code,ih]
  have a : ForestDigits.aux sc h.root h.ls (fun _ => 0) = 0 := by
    unfold ForestDigits.aux
    rw [z,hr,IntModule.zero_zsmul]
    have e := sc.halves (0 : P)
    grind
  have auxEq : (price x).aux + (price y).aux = 0 := congrArg Lex.aux zero
  rw [h.height x,h.height y] at auxEq
  have sm : ParityRoute.small (fun _ : D => 0) := fun _ => by simp
  have dz : ∀ i, m.digit x i + m.digit y i = 0 := by
    intro i
    by_cases hi : i ∈ h.ls
    · have e := ForestDigits.sumAux sc (ls := h.ls) (root := h.root)
        (h.bound x) (h.bound y) sm sm (by rw [auxEq,a]; grind) i hi
      omega
    rw [h.support x i hi, h.support y i hi]
    rfl
  rcases Nat.le_total (m.depth (m.unit y)) (m.depth (m.unit x)) with le|le
  · obtain ⟨i,hi,nz⟩ := ForestSidon.witness m xy le
    have := m.off y _ xy.symm le i hi
    have := dz i
    omega
  obtain ⟨i,hi,nz⟩ := ForestSidon.witness m xy.symm le
  have := m.off x _ xy le i hi
  have := dz i
  omega


#print axioms depthBound
#print axioms straddle
#print axioms outside
#print axioms excluded
#print axioms noSecond
#print axioms immediate
#print axioms initial
end ForestAfter
