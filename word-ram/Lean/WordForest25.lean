import ForestTransport
import WordTags

/-! Coordinate transport for the actual ForestTransport.Forest signature.
The transition system still needs to supply these local equations. -/
namespace WordForest25
open ForestTransport WordGram
variable {X K D B : Type}

structure VectorStep (s : Forest X K D) (v : X → D → Int) (o : D → Int) : Prop where
  root : ∀ x, s.parent (s.unit x) = none →
    ∀ i, v x i - o i = 2*s.part x i
  child : ∀ x r, s.parent (s.unit x) = some r →
    ∀ i, v x i - v r i = 2*s.part x i

def Rep (s : Forest X K D) (v : X → D → Int) (o : D → Int) : Prop :=
  ∀ x i, v x i = o i + 2*s.digit x i

variable {s : Forest X K D} {v : X → D → Int} {o : D → Int}

theorem VectorStep.encode (h : VectorStep s v o) : Rep s v o := by
  intro x
  apply s.along (fun x => ∀ i, v x i = o i + 2*s.digit x i) _ _ x
  · intro x hp i
    rw [s.atRoot hp]
    have z := h.root x hp i
    omega
  · intro x r hp ih i
    rw [s.atChild hp]
    have z := h.child x r hp i
    have p := ih i
    omega

theorem Rep.local (h : Rep s v o) : VectorStep s v o := by
  constructor
  · intro x p i
    rw [h x i,s.atRoot p]
    omega
  · intro x r p i
    rw [h x i,h r i,s.atChild p]
    omega

theorem Rep.finiteRelative (h : Rep s v o) (x : X) (i : D) (absent : i ∉ s.ls) :
    v x i - o i = 0 := by
  rw [h x i,s.supported x i absent]
  omega

theorem Rep.relativeBound (h : Rep s v o) (x : X) (i : D) :
    -4 ≤ v x i - o i ∧ v x i - o i ≤ 4 := by
  have a := s.bounded x i
  rw [h x i]
  omega

theorem Rep.differenceBound (h : Rep s v o) (x y : X) (i : D) :
    -8 ≤ v x i - v y i ∧ v x i - v y i ≤ 8 := by
  have a := h.relativeBound x i
  have b := h.relativeBound y i
  omega

def pairDifference (v : X → D → Int) (x y u w : X) (i : D) :=
  combination v [(x,1),(y,1),(u,-1),(w,-1)] i

theorem Rep.pairDifference_eq (h : Rep s v o) (x y u w : X) (i : D) :
    pairDifference v x y u w i =
      2*(s.digit x i+s.digit y i-s.digit u i-s.digit w i) := by
  simp only [pairDifference,combination]
  rw [h x i, h y i, h u i, h w i]
  omega

theorem Rep.pairDifferenceBound (h : Rep s v o) (x y u w : X) (i : D) :
    -16 ≤ pairDifference v x y u w i ∧ pairDifference v x y u w i ≤ 16 := by
  rw [h.pairDifference_eq]
  have a := s.bounded x i
  have b := s.bounded y i
  have c := s.bounded u i
  have d := s.bounded w i
  omega

/-- Cover only the finite active support. The true coordinate type can
be Nat; the common clock cancels even outside the active support. -/
theorem Rep.finiteSidon (h : Rep s v o)
    (cells : B → List D) (bs : List B) (cover : s.ls ⊆ bs.flatMap cells)
    (G : B → X → X → Int) (valid : ∀ b ∈ bs, G b = gram v (cells b))
    (x y u w : X) (xy : s.unit x ≠ s.unit y) (uw : s.unit u ≠ s.unit w)
    (tie : (scan v cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 = .eq) :
    x = u ∧ y = w ∨ x = w ∧ y = u := by
  rw [scan_correct _ _ _ _ _ valid,lexSign_eq] at tie
  apply ForestSidon.sidon s.model xy uw
  intro i
  change s.digit x i + s.digit y i = s.digit u i + s.digit w i
  by_cases on : i ∈ s.ls
  · have t : pairDifference v x y u w i = 0 := tie i (cover on)
    rw [h.pairDifference_eq] at t
    omega
  simp only [s.supported _ i on,Int.zero_add]

theorem VectorStep.finiteSidon (h : VectorStep s v o)
    (cells : B → List D) (bs : List B) (cover : s.ls ⊆ bs.flatMap cells)
    (G : B → X → X → Int) (valid : ∀ b ∈ bs, G b = gram v (cells b))
    (x y u w : X) (xy : s.unit x ≠ s.unit y) (uw : s.unit u ≠ s.unit w)
    (tie : (scan v cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 = .eq) :
    x = u ∧ y = w ∨ x = w ∧ y = u :=
  h.encode.finiteSidon cells bs cover G valid x y u w xy uw tie

/-- The four-operand equal-clock comparison has no base-32 carry,
including after doubling. This does not cover unrelated price comparisons. -/
theorem Rep.pairScanRadix (h : Rep s v o)
    (cells : B → List D) (bs : List B)
    (G : B → X → X → Int) (valid : ∀ b ∈ bs, G b = gram v (cells b))
    (x y u w : X) :
    (scan v cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 =
      WordTags.sign32
        (WordTags.horner32 (pairDifference v x y u w) 0 (bs.flatMap cells)) := by
  apply WordTags.scan_radix _ _ _ _ _ valid
  intro i _
  have b := h.pairDifferenceBound x y u w i
  change -31 ≤ pairDifference v x y u w i ∧ pairDifference v x y u w i ≤ 31
  omega

#print axioms Rep.pairScanRadix
#print axioms VectorStep.encode
#print axioms Rep.pairDifferenceBound
#print axioms VectorStep.finiteSidon
end WordForest25
