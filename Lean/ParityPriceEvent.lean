import ParityPriceMotion

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A first dual event for every nonterminal initial basis. -/
namespace ParityPriceEvent
open Lean.Grind ParityCode ParityPrice ParityPriceDigits ParityPad ParityCollision
  ParityDefect ParityGuard ParityDecode ParityBud ParityProgressNext
  ParityProgressSlope ParityShieldPort ParityProgressWitness ParityPriceMotion

variable {P F : Type} [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [Field F] [DecidableEq F] (u : Input F P) (sc : Scalars P) {t : ParityInit.Table Nat F}

abbrev Valid (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) :=
  ParityInit.Valid (matrix u) u.rows (ends (lines u)) (cost (weight u sc) (half sc)) t

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq F] in
theorem split (v : Valid u sc t) (i j : Nat) (nz : t.M i j ≠ 0) :
    i ∈ t.B ∧ j ∉ t.B ∧ i ≠ j := by
  obtain ⟨hi,hj⟩ := v.panel _ _ nz
  have h := (List.nodup_append.mp (v.part.nodup_iff.mp (nd u))).2.2
  exact ⟨hi,fun e => h _ e _ hj rfl,h _ hi _ hj⟩

omit [LT P] [Std.LawfulOrderLT P] [DecidableEq F] in
theorem feasible (v : Valid u sc t) (i j : Nat) (nz : t.M i j ≠ 0) :
    0 ≤ (initial u sc t.B).h i + (initial u sc t.B).h j := by
  obtain ⟨hi,hj,_⟩ := split u sc v _ _ nz
  have h := v.df2 _ _ nz
  simp only [initial,signed,if_pos hi,if_neg hj]
  grind

omit [DecidableEq F] in
theorem closed (v : Valid u sc t) : Closed (initial u sc t.B) t.M := by
  intro i j out _ eq
  apply Classical.byContradiction
  intro nz
  obtain ⟨hi,hj,_⟩ := split u sc v _ _ nz
  exact out (ParityPriceDigits.separate u sc hi hj eq)

def ray (v : Valid u sc t) :
    Ray (lines u) t.B S pair [] (cuts u t) [] (initial u sc t.B)
      (initial u sc t.B).h (fun _ => 0) [] (role u t.B) t.M where
  vert := fun δ => vert u t.B (cuts u t) (initial u sc t.B).h δ
  cut := fun δ _ => δ
  motion := fun δ _ => motion u t.B _ (nodup u t) _ δ
  nonneg := by intros; grind
  positive := by simp
  prices := by intros; left; grind
  speed := fun δ _ v => speed u t.B _ (nodup u t) (enabled u t) _ δ v
  contact := by intros; exact ⟨rfl,rfl⟩
  localDF := by
    intro i j nz _
    rw [zero_sep]
    exact feasible u sc v i j nz
  internal := by
    intro δ _ i j nz inn
    have same : i/2=j/2 := Classical.byContradiction inn
    obtain ⟨a,b⟩ := still u t (initial u sc t.B).h δ i j nz (split u sc v i j nz).2.2 same
    rw [a,b,internal_sep _ _ _ _ same,zero_sep]

def prices (t : ParityInit.Table Nat F) (δ : Lex P) :=
  vert u t.B (cuts u t) (initial u sc t.B).h δ

structure Event (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (δ : Lex P) : Prop where
  pos : 0 < δ
  first : First (initial u sc t.B) (limit []) t.M (δ+δ)
  opened : ¬ Closed (advance (initial u sc t.B) δ) t.M
  dual : ∀ i j, t.M i j ≠ 0 →
    sep S (fun _ => δ) (cuts u t) i j ≤ prices u sc t δ i + prices u sc t δ j
  speed : ∀ x, height S (cuts u t) (prices u sc t δ) (fun _ => δ) x =
      (advance (initial u sc t.B) δ).h x

theorem beginning (even : u.m % 2 = 0) (pos : 0 < defect t.B (lines u))
    (v : Valid u sc t) : ∃ δ : Lex P, Event u sc t δ := by
  let r := ray u sc v
  have n : (t.B++t.N++ends (([]:List Nat).map pair)).Nodup := by
    simpa [ends] using v.part.nodup_iff.mp (nd u)
  have h : ParityGuard.Feasible (initial u sc t.B) t.M := fun i j _ => feasible u sc v i j
  have eps : 0 < (scalars sc).unitW := by have := (scalars sc).positive; grind
  obtain ⟨δ,hd,first⟩ := ParityProgressNext.first r v.part n v.basis pos
    (disjoint u) (padded u even) v.rep h (closed u sc v) v.panel _ eps
    (fun x => ⟨_,halves sc x⟩)
  refine ⟨δ,hd,first,update_opens first.1 (by simp [limit]),?_,?_⟩
  · have f := (legal r h (closed u sc v) hd first.2).2
    simp only [List.nil_append,List.append_nil] at f
    exact f
  · have s := r.speed δ hd
    simp only [List.nil_append,List.append_nil] at s
    exact s

def graph (t : ParityInit.Table Nat F) (δ : Lex P) : ParityBR.Graph Nat where
  edge i j := ParityNonzero.edge t.M t.B t.N i j ∧
    sep S (fun _ => δ) (cuts u t) i j = prices u sc t δ i + prices u sc t δ j
  pos c := ∃ k ∈ cuts u t, 0 < δ ∧ c = (fun i => S k i = true)

variable {δ : Lex P}

def dual (e : Event u sc t δ) : ParityTight.Dual (graph u sc t δ)
    (ParityNonzero.edge t.M t.B t.N) Nat (Lex P) where
  h := prices u sc t δ
  S := S
  q := fun _ => δ
  cs := cuts u t
  nonneg := by have := e.pos; intros; grind
  feasible := by
    rintro i j (⟨_,_,nz⟩|⟨_,_,nz⟩)
    · exact e.dual _ _ nz
    · rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
      exact e.dual _ _ nz
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

omit [LT P] [Std.LawfulOrderLT P] in
theorem boundary (e : Event u sc t δ) (i j : Nat) (ne : i/2 ≠ j/2) :
    sep S (fun _ => δ) (cuts u t) i j = prices u sc t δ i + prices u sc t δ j ↔
      (advance (initial u sc t.B) δ).h i + (advance (initial u sc t.B) δ).h j = 0 := by
  rw [←e.speed,←e.speed,ParityProgressNext.separate (by
    intro k _ x
    simp [S] at x ⊢
    exact fun h => ne (x.trans h.symm))]
  unfold height
  grind

omit [LT P] [Std.LawfulOrderLT P] in
theorem contact (v : Valid u sc t) (e : Event u sc t δ) :
    ∃ i j, i ∈ t.B ∧ j ∈ t.N ∧ i/2 ≠ j/2 ∧
      Converging (initial u sc t.B) i j ∧ (graph u sc t δ).edge i j := by
  obtain ⟨i,j,c,h,nz⟩ := e.first.1.resolve_left (by simp [limit])
  obtain ⟨hi,hj⟩ := v.panel i j nz
  refine ⟨i,j,hi,hj,c.1,c.2.2,.inl ⟨hi,hj,nz⟩,?_⟩
  exact (boundary u sc e i j c.1).mpr ((converging_time c.2.2).2.mp h)

#print axioms split
#print axioms feasible
#print axioms closed
#print axioms beginning
#print axioms boundary
#print axioms contact
end ParityPriceEvent
