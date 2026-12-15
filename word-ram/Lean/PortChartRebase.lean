import ForestLine
import ParityPriceRead

/-! Algebra behind reusing a normal port's old signed subset ParityRoute.code after
a basis change. Selected lines turn their signs. Subtracting *exactly*
their old support never creates a double coefficient; only a port
whose entire old support was selected loses its nonempty witness. -/
namespace PortChartRebase
open Lean.Grind ParityCode ParityRoute ParityPrice ForestChain
set_option linter.unusedSectionVars false

variable {L : Type} {ls : List L} {σ τ f g : L → Int} {C : L → Prop}

def Thin (ls : List L) (σ : L → Int) (C : L → Prop) (g : L → Int) : Prop :=
  ∀ l,g l≠0 → C l ∧ l∈ls ∧ g l=σ l

theorem codeMinus (f g : L → Int) (ls : List L) :
    ParityRoute.code (fun l=>f l-g l) ls=ParityRoute.code f ls-ParityRoute.code g ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [ParityRoute.code,ih];omega

theorem difference (old : Good ls σ C f) (shift : Thin ls σ C g)
    (turn : ∀ l,τ l=if g l=0 then σ l else -σ l)
    (bound : small τ) (neq : ∃ l,f l≠g l) :
    Good ls τ C (fun l=>f l-g l) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,ne⟩ := neq
    exact ⟨l,by omega⟩
  · intro l ne
    change f l-g l≠0 at ne
    by_cases z : g l=0
    · have n : f l≠0 := by omega
      obtain ⟨c,m,q⟩ := old.used l n
      rw [turn,ite_eq_left z,z,Int.sub_zero,q]
      exact ⟨c,m,rfl⟩
    obtain ⟨c,m,q⟩ := shift l z
    have fz : f l=0 := by
      apply Classical.byContradiction
      intro other
      have e := (old.used l other).2.2
      omega
    rw [turn,ite_eq_right z,fz,Int.zero_sub,q]
    exact ⟨c,m,rfl⟩
  · intro l
    change -2≤f l-g l ∧ f l-g l≤2
    by_cases z : g l=0
    · simpa [z] using old.small l
    by_cases fz : f l=0
    · have h := bound l
      rw [turn,ite_eq_right z,←(shift l z).2.2] at h
      simpa [fz] using h
    have a := (old.used l fz).2.2
    have b := (shift l z).2.2
    omega

theorem differenceInside (old : Good ls σ C f) (shift : Thin ls σ C g)
    (turn : ∀ l,C l → τ l=if g l=0 then σ l else -σ l)
    (bound : ∀ l,C l → -2≤τ l ∧ τ l≤2) (neq : ∃ l,f l≠g l) :
    Good ls τ C (fun l=>f l-g l) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,ne⟩ := neq
    exact ⟨l,by omega⟩
  · intro l ne
    change f l-g l≠0 at ne
    by_cases z : g l=0
    · have n : f l≠0 := by omega
      obtain ⟨c,m,q⟩ := old.used l n
      rw [turn l c,ite_eq_left z,z,Int.sub_zero,q]
      exact ⟨c,m,rfl⟩
    obtain ⟨c,m,q⟩ := shift l z
    have fz : f l=0 := by
      apply Classical.byContradiction
      intro other
      have e := (old.used l other).2.2
      omega
    rw [turn l c,ite_eq_right z,fz,Int.zero_sub,q]
    exact ⟨c,m,rfl⟩
  · intro l
    change -2≤f l-g l ∧ f l-g l≤2
    by_cases z : g l=0
    · simpa [z] using old.small l
    by_cases fz : f l=0
    · have c := (shift l z).1
      have h := bound l c
      rw [turn l c,ite_eq_right z,←(shift l z).2.2] at h
      simpa [fz] using h
    have a := (old.used l fz).2.2
    have b := (shift l z).2.2
    omega

theorem vanishes (f g : L → Int) : (∀ l,f l-g l=0) ↔ f=g := by
  constructor
  · intro h
    funext l
    have := h l; omega
  · intro e l
    rw [e,Int.sub_self]

/-- Complementary full-closure signatures. A vanished short code is not
interchangeable with this full signed one, even in a field of characteristic
two: the signature is decoded in the exact ordered price group. -/
theorem full [DecidablePred C] (total : ∀ l,g l≠0 → C l ∧ g l=σ l)
    (turn : ∀ l,τ l=if g l=0 then σ l else -σ l)
    (included : ∀ l,C l → l∈ls) (someLine : ∃ l,C l)
    (units : ∀ l,C l → σ l≠0) (bound : small τ) :
    ∃ q : L → Int, Good ls τ C q ∧ ∀ l,
      q l=(if C l then σ l else 0)-2*g l := by
  let q := fun l => if C l then τ l else 0
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨l,m⟩ := someLine
    refine ⟨l,?_⟩
    change (if C l then τ l else 0)≠0
    rw [ite_eq_left m,turn]
    split <;> have := units _ m <;> omega
  · intro l ne
    by_cases m : C l
    · exact ⟨m,included _ m,ite_eq_left m⟩
    have z : q l=0 := ite_eq_right m
    exact False.elim (ne z)
  · intro l
    change -2≤q l ∧ q l≤2
    by_cases m : C l
    · change (-2≤(if C l then τ l else 0) ∧ (if C l then τ l else 0)≤2)
      rw [ite_eq_left m]
      exact bound l
    change (-2≤(if C l then τ l else 0) ∧ (if C l then τ l else 0)≤2)
    rw [ite_eq_right m]
    decide
  · intro l
    change (if C l then τ l else 0)=(if C l then σ l else 0)-2*g l
    by_cases m : C l
    · rw [ite_eq_left m,ite_eq_left m,turn]
      by_cases h : g l=0
      · simp [h]
      rw [ite_eq_right h,(total _ h).2]
      omega
    rw [ite_eq_right m,ite_eq_right m]
    have z := Classical.byContradiction (fun h => m (total l h).1)
    omega

variable {F P : Type} [IntModule P] [LE P] {sc : Scalars P} {x δ : Lex P}

theorem priced (old : Good ls σ C f) (shift : Thin ls σ C g)
    (turn : ∀ l,τ l=if g l=0 then σ l else -σ l)
    (bound : small τ) (neq : ∃ l,f l≠g l)
    (prior : ParityPriceRead.Enc sc x (ParityRoute.code f ls)) (fee : ParityPriceRead.Enc sc δ (ParityRoute.code g ls)) :
    Good ls τ C (fun l=>f l-g l) ∧
    ParityPriceRead.Enc sc (x+ -δ) (ParityRoute.code (fun l=>f l-g l) ls) := by
  refine ⟨difference old shift turn bound neq,?_⟩
  have h := ParityPriceRead.add sc prior (ParityPriceRead.neg sc fee)
  rw [codeMinus,Int.sub_eq_add_neg]
  exact h

theorem pricedInside (old : Good ls σ C f) (shift : Thin ls σ C g)
    (turn : ∀ l,C l → τ l=if g l=0 then σ l else -σ l)
    (bound : ∀ l,C l → -2≤τ l ∧ τ l≤2) (neq : ∃ l,f l≠g l)
    (prior : ParityPriceRead.Enc sc x (ParityRoute.code f ls))
    (fee : ParityPriceRead.Enc sc δ (ParityRoute.code g ls)) :
    Good ls τ C (fun l=>f l-g l) ∧
    ParityPriceRead.Enc sc (x+ -δ) (ParityRoute.code (fun l=>f l-g l) ls) := by
  refine ⟨differenceInside old shift turn bound neq,?_⟩
  have h := ParityPriceRead.add sc prior (ParityPriceRead.neg sc fee)
  rw [codeMinus,Int.sub_eq_add_neg]
  exact h

#print axioms pricedInside

theorem zeroCode (ls : List L) : ParityRoute.code (fun _=>0) ls=0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [ParityRoute.code,ih]

theorem liveCode (gf : Good ls σ C f) : ParityRoute.code f ls≠0 := by
  intro no
  obtain ⟨l,ne⟩ := gf.live
  have m := (gf.used l ne).2.1
  have zero : small (fun _ : L => (0:Int)) := by intro l; change -2≤(0:Int) ∧ 0≤2; decide
  have p := recover gf.small zero zero zero ls (by rw [no,zeroCode]) l m
  change f l-0=0-0 at p
  omega

theorem nonzero [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (fitted : Good ls σ C f) (price : ParityPriceRead.Enc sc x (ParityRoute.code f ls)) :
    x.aux≠0 := by
  intro off
  have E : ParityPriceRead.Enc sc x 0 := by
    change x.aux+x.aux=_
    rw [off,IntModule.zero_zsmul]
    grind
  exact liveCode fitted ((ParityPriceRead.decode sc price).symm.trans (ParityPriceRead.decode sc E))

#print axioms nonzero
#print axioms difference
#print axioms priced
#print axioms full
end PortChartRebase
