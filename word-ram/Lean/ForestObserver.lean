import ForestEven

/-!
An odd price observer valid even at a half-integral shift. Twice a
sender price is encodable at any sender-sender collision. Round half
of that integer to the nearest even integer on a tie, leaving integral
values unchanged. This is odd and exactly covariant for all translations
by an even integer. The latter is precisely the normal-arc lemma.
-/
namespace ForestLine.Observer
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ForestChain ParityPriceRead ParityRoute

def halfEven (m : Int) : Int := m / 2 + if m % 4 = 3 then 1 else 0

theorem odd (m : Int) : halfEven (-m) = -halfEven m := by
  unfold halfEven
  split <;> split <;> omega

theorem translated (m n : Int) (even : n % 2 = 0) :
    halfEven (n+n+m) = n + halfEven m := by
  unfold halfEven
  split <;> split <;> omega

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {x y : Lex P} {n : Int}

noncomputable def observe (sc : Scalars P) (x : Lex P) :=
  halfEven (ParityPriceRead.read sc (x+x))

theorem cancels (sc : Scalars P) (x y : Lex P) (e : x + y = 0) :
    observe sc x + observe sc y = 0 := by
  rw [observe,observe,show y+y = -(x+x) by grind,negative,odd]
  omega

theorem contrast (encoded : ∃ m, Enc sc (y+y) m)
    (pay : Enc sc (x-y) n) (even : n%2=0) : observe sc x = n + observe sc y := by
  obtain ⟨m,h⟩ := encoded
  have e := ParityPriceRead.add sc (ParityPriceRead.add sc pay pay) h
  rw [show x-y+(x-y)+(y+y) = x+x by grind] at e
  rw [observe,observe,ParityPriceRead.decode sc e,ParityPriceRead.decode sc h,translated m n even]

variable [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}
  {b : Capture P} {i l : Nat}

theorem doubled (col : q.Collision c b) (hi : i ∈ b.state.R) :
    ∃ n, Enc sc (b.state.h i + b.state.h i) n := by
  obtain ⟨_,a⟩ := col.chronicle.senderEnc col.hit.live
  obtain ⟨_,d⟩ := col.chronicle.senderEnc col.pair
  obtain ⟨_,p⟩ := col.chronicle.senderEnc hi
  have e := ParityPriceRead.add sc (ParityPriceRead.add sc p p)
    (ParityPriceRead.neg sc (ParityPriceRead.add sc a d))
  generalize es : b.state.time + z.time = μ at e
  have h := col.hit.height
  rw [show b.state.h i + μ + (b.state.h i + μ) +
      -(b.state.h b.i + μ + (b.state.h b.j + μ)) =
      b.state.h i + b.state.h i by grind] at e
  exact ⟨_,e⟩

theorem relative (h : Readout c q) (col : q.Collision c b)
    (np : q.parent ≠ none) (live : q.node.live l) :
    observe sc (b.state.h (bud u)) + observe sc (b.state.h l) =
      code (q.node.tag l) (ids u) := by
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp np
  have a := q.price _ live
  rw [pr,Edit.base] at a
  have item : q.initial (axis r) := .inr r.property
  have old := col.chronicle.retained item
  have inner := col.chronicle.retained (x:=l) (.inl live)
  rw [←old,←inner,show b.state.h l + b.state.time - (b.state.h (axis r) + b.state.time) =
      b.state.h l - b.state.h (axis r) by grind] at a
  have eq : q.parent.map axis = some (axis r) := by rw [pr]; rfl
  have tight := col.chronicle.pivotHeight eq
  have cov := contrast (doubled col (col.chronicle.market.pattern.keep _ item)) a
    (h.chosen.evenCode np live)
  have can := cancels sc _ _ tight
  omega

#print axioms odd
#print axioms translated
#print axioms cancels
#print axioms contrast
#print axioms doubled
#print axioms relative

end ForestLine.Observer
