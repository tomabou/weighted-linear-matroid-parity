import BoardShadow
/-!
Exact-height view for proof of a real masked deletion. Reverse one clock
step on the true post-step heights. The auxiliary prior Book differs
from the recorded one only on forever-hidden prices. Its roles, support,
timing and catalogue are unchanged. This allows the exact-price
rerouting results to apply without a fictitious physical reset.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildLive
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {i j d t r x y k : Nat} {b : RebuildLive.State F (Lex P)}
  {δ : Lex P} {f : Nat → Lex P}

def recolor (s : Log F P) (f : Nat → Lex P) :=
  {s with desk := {s.desk with s := {s.desk.s with g := {s.desk.s.g with h := f}}}}

def samePrice (s : Log F P) (f : Nat → Lex P) :=
  ∀ i ∈ s.desk.shelf.axes, s.Seen i → f i = s.desk.s.g.h i

def sealedSides (s : Log F P) :=
  ∀ i j, Outside s.desk.s.g i j → Touch s.desk.shelf.M i j → s.Seen i

def earlier (s : Log F P) (b : RebuildLive.State F (Lex P)) (δ : Lex P) (i : Nat) :=
  move (s.desk.s.g.role i) (BoardHeight.h b i) (-δ)

def before (s : Log F P) (b : RebuildLive.State F (Lex P)) (δ : Lex P) :=
  s.recolor (s.earlier b δ)

omit [Field F] in
theorem reflect (chart : Charted s b) (correct : (s.tick δ).Mirror b) :
    s.samePrice (s.earlier b δ) := by
  intro i live seen
  have paid := correct i (chart.axes.mem_iff.mp live) seen
  unfold earlier
  rw [←paid]
  change move (s.desk.s.g.role i) (move (s.desk.s.g.role i) (s.desk.s.g.h i) δ) (-δ) =
    s.desk.s.g.h i
  cases s.desk.s.g.role i <;> simp only [move] <;> grind only

omit [Field F] in
theorem earlierDisplays (chart : Charted s b) :
    Displays ((s.before b δ).tick δ) b := by
  refine ⟨chart.axes,chart.matrix,?_,chart.dummies,chart.extras⟩
  intro i _
  change move (s.desk.s.g.role i) (move (s.desk.s.g.role i) (BoardHeight.h b i) (-δ)) δ = _
  cases s.desk.s.g.role i <;> simp only [move] <;> grind only

variable [LE P] {sc : Scalars P}

theorem samePrice.candidate (h : s.samePrice f) (v : s.desk.LiveState sc)
    (e : s.desk.s.candidate i = true) : f i = s.desk.s.g.h i :=
  h i (v.bound i e) (.inr e)

theorem samePrice.sender (h : s.samePrice f) (v : s.desk.LiveState sc)
    (e : s.desk.s.g.role i = .plus) : f i = s.desk.s.g.h i :=
  h.candidate v (v.book.candidate e)

theorem samePrice.backward (h : s.samePrice f) (v : s.desk.LiveState sc)
    {n : ForestChain.Node Nat s.desk.s.ls (s.desk.s.Own k)}
    (o : s.desk.s.Backward sc k d n) : (s.recolor f).desk.s.Backward sc k d n := by
  refine ⟨o.parent,o.names,o.ports,o.stem,o.entry,?_,o.normal⟩
  intro a m
  have eq := h.candidate v ((o.ports _).mpr (.inl m)).1
  have stem := h.sender v ((o.names _).mpr rfl).1
  change ParityPriceRead.Enc sc (f a - -f d) _
  rw [eq,stem]
  exact o.price _ m

theorem samePrice.catalogue (h : s.samePrice f) (v : s.desk.LiveState sc) :
    (s.recolor f).desk.s.Catalogue sc := by
  constructor
  · intro x sx
    change s.desk.s.g.role x = .plus at sx
    rcases v.book.card _ sx with ⟨n,o⟩|⟨z,n,o⟩
    · refine .inl ⟨n,o.names,o.ports,?_,o.normal⟩
      intro a m
      have eq := h.candidate v ((o.ports _).mpr (.inl m)).1
      have peq : (s.recolor f).desk.s.input (s.desk.s.prev (s.desk.s.g.block x)) =
          s.desk.s.input (s.desk.s.prev (s.desk.s.g.block x)) := by
        cases pa : s.desk.s.prev (s.desk.s.g.block x) with
        | none => rfl
        | some r => exact h.sender v (v.book.parent _ _ sx pa).1
      change ParityPriceRead.Enc sc
        (f a - (s.recolor f).desk.s.input (s.desk.s.prev (s.desk.s.g.block x))) _
      rw [eq,peq]
      exact o.price a m
    exact .inr ⟨z,n,h.backward v o⟩
  intro x r sx pa
  obtain ⟨sr,level,np,tight⟩ := v.book.parent x r sx pa
  refine ⟨sr,level,np,?_⟩
  change f r + f (s.desk.s.gate (s.desk.s.g.block x)) = 0
  rw [h.sender v sr,h.candidate v (v.book.entrance sx pa).1]
  exact tight

theorem samePrice.transfer (h : s.samePrice f) (v : s.desk.LiveState sc)
    (barrier : s.sealedSides) : (s.recolor f).desk.LiveState sc := by
  refine ⟨v.sparse,h.catalogue v,v.links,v.bound,?_,?_,v.active,v.idle⟩
  · intro a c r z ma mc pa pc sep out eq hit
    have sr := (v.book.parent a r ma pa).1
    have sz := (v.book.parent c z mc pc).1
    change f r + f z = 0 at eq
    rw [h.sender v sr,h.sender v sz] at eq
    exact v.protect a c r z ma mc pa pc sep out eq hit
  intro i j off nz
  obtain ⟨a,c⟩ := v.sparse.2 _ _ nz
  change 0 ≤ f i + f j
  rw [h _ (List.mem_append_left _ a) (barrier i j off (.inl nz)),
      h _ (List.mem_append_right _ c) (barrier j i (Ne.symm off) (.inr nz))]
  exact v.dual _ _ off nz

theorem beforeLive (chart : Charted s b) (correct : (s.tick δ).Mirror b)
    (v : s.desk.LiveState sc) (barrier : s.sealedSides) :
    (s.before b δ).desk.LiveState sc ∧ Displays ((s.before b δ).tick δ) b :=
  ⟨(reflect chart correct).transfer v barrier,earlierDisplays chart⟩

#print axioms reflect
#print axioms earlierDisplays
#print axioms samePrice.transfer
#print axioms beforeLive
end BoardCalendar.Log
