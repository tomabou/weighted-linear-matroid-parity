import ParityInvariantRequest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The post mask from the constructed exchanges agrees on real labels
with the corrected source formula and the ordinary deletion formula. -/
namespace ParityInvariantWitness
open Lean.Grind ParityCode ParityBridge ParityBud ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariantPrice ParityInvariantCuts
  ParityPeelPass ParityConnectWitness ParityInvariant ParityInvariantPost
  ParityInvariantRequest ParitySource ParityOptimal ParityProgressShape

variable {I : Type} [DecidableEq I] {v : Endpt I}
  {D U : Endpt I → Bool} {R : Endpt I → Endpt I → Bool}

inductive Formula (D : Endpt I → Bool) (v : Endpt I) : (Endpt I → Bool) → Prop where
  | ordinary (R : Endpt I → Endpt I → Bool) (lines : ∀ i, full D i)
      (routes : ∀ i, full (R (anchor D v)) i)
      (member : R (anchor D v) (anchor D v) = true) :
      Formula D v (standard D R v)
  | source {s : I} {W : Endpt I → Bool} {R : Endpt I → Endpt I → Bool}
      (data : LocalData s D W R) : Formula D v (corrected s D W R v)

theorem ordinary (path : ∀ i, full D i) (route : ∀ i, full (R (anchor D v)) i)
    (mem : R (anchor D v) (anchor D v) = true) :
    let X := diff (standard D R v) D
    X v = false ∧ X (other v) = true ∧ ∀ j, j ≠ v.1 → full X j := by
  rcases v with ⟨i,b⟩
  have p := full_both D i b (path i)
  have n : b ≠ !b := by cases b <;> decide
  have same := full_both (R (anchor D (i,b))) i b (route i)
  refine ⟨?_,?_,?_⟩
  · cases q : D (i,b) <;> simp [diff,standard,anchor,other,q,n] at mem same ⊢ <;> grind
  · cases q : D (i,b) <;> simp [diff,standard,anchor,other,q,p,Ne.symm n] at mem same ⊢ <;> grind
  intro j hj
  have hn : ∀ c : Bool, (j,c) ≠ anchor D (i,b) := by
    intro c
    unfold anchor other
    split <;> exact fun e => hj (congrArg Prod.fst e)
  have a := route j
  have b' := path j
  unfold full at a b' ⊢
  simp [diff,standard,hn,a,b']

theorem formula (f : Formula D v U) :
    let X := diff U D
    X v = false ∧ X (other v) = true ∧ ∀ j, j ≠ v.1 → full X j := by
  cases f with
  | ordinary _ a b c => exact ordinary a b c
  | source a => exact corrected_pairs a v

def mask (vs : List Nat) (i : Nat) := decide (i ∈ vs)

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' V₀ V₁ X Y : List Nat} {J : Nat}
  {z : Collision u B B' Q}

def Endpoints (z : Collision u B B' Q) (J : Nat) (V₀ V₁ X Y : List Nat) :=
  ∀ (I : Type) [DecidableEq I] (orig : Endpt I → Nat) (v : Endpt I),
    (∀ x, z.dual.S J (orig x) = true) →
    Formula (mask (pivot z) ∘ orig) v (mask (V₀++V₁) ∘ orig) →
    orig v ∉ X++Y ∧ orig (other v) ∈ X++Y ∧
      ∀ j, j ≠ v.1 → full (mask (X++Y) ∘ orig) j

theorem endpoints (m : Moved z J V₀ V₁ X Y) : Endpoints z J V₀ V₁ X Y := by
  intro I _ orig v inside f
  have eq : diff (mask (V₀++V₁) ∘ orig) (mask (pivot z) ∘ orig) = mask (X++Y) ∘ orig := by
    funext x
    have h := m (orig x)
    rw [inside] at h
    by_cases a : orig x ∈ V₀++V₁ <;> by_cases b : orig x ∈ pivot z <;>
      simp [mask,diff,a,b,h]
  have h := formula f
  rw [eq] at h
  exact ⟨by simpa [mask] using h.1,by simpa [mask] using h.2.1,h.2.2⟩

def tip (p : Gate Nat) := if p.tipRow then p.row else p.col

structure Witness (z : Collision u B B' Q) (M : Nat → Nat → F) (h : Nat → Q)
    (J : Nat) (V₀ V₁ X Y : List Nat) : Prop where
  moved : Moved z J V₀ V₁ X Y
  real : Endpoints z J V₀ V₁ X Y
  row : X ⊆ rows z
  col : Y ⊆ cols z
  live : ∀ i ∈ X++Y, z.dual.S J i = true ∧ i ∉ deleted z
  slots : ∀ p ∈ gates z,
    (p.row ∈ X ↔ z.dual.S J p.row = true) ∧ (p.col ∈ Y ↔ z.dual.S J p.col = true)
  self : J ∈ z.old++z.new →
    tip (active z J) ∈ X++Y ∧ ParityShieldPort.bud (active z J) ∉ X++Y
  regular : ParityConnectJoin.Regular M X Y
  determinant : minor M X Y ≠ 0
  balanced : gap z.dual.S z.dual.cs (post z h) z.dual.q (X++Y) = 0

def All (z : Collision u B B' Q) (M : Nat → Nat → F) (h : Nat → Q) :=
  ∀ J V₀ V₁, Interior z J V₀ V₁ → ∃ X Y, Witness z M h J V₀ V₁ X Y

variable {M : Nat → Nat → F} {h : Nat → Q}

theorem build (waiting : ∀ J I F₀ R₀ C₀ V₀ V₁ Alt X Y,
    Request z.dual B' z.N' z.R z.Z (z.old.map z.gate) (replacements z)
      J I F₀ R₀ C₀ V₀ V₁ Alt X Y →
    GoodWitness M z.dual.S z.dual.q z.dual.cs (unsigned z h) X Y) :
    All z M h := by
  intro J V₀ V₁ input
  obtain ⟨X,Y,m,I,F₀,R₀,C₀,Alt,req⟩ := generate input
  obtain ⟨reg,paid⟩ := waiting J I F₀ R₀ C₀ V₀ V₁ Alt X Y req
  refine ⟨X,Y,m,endpoints m,req.postRows,req.postCols,?_,?_,?_,reg,
    ParityConnectJoin.minor_ne reg,?_⟩
  · exact fun i hi => ⟨req.contained _ hi,(remains input m i hi).2⟩
  · intro p hp
    exact ⟨⟨fun t => req.contained _ (List.mem_append_left _ t),req.dummyRows _ hp⟩,
      ⟨fun t => req.contained _ (List.mem_append_right _ t),req.dummyCols _ hp⟩⟩
  · intro jm
    obtain ⟨member,ports⟩ := indexed z jm
    have left := (ParityConnectGate.side ports).1
    have right := (ParityConnectGate.side ports).2
    cases q : (active z J).tipRow
    · simp only [q,Bool.not_false] at left right
      simp only [tip,ParityShieldPort.bud,q,Bool.false_eq_true,↓reduceIte]
      exact ⟨List.mem_append_right _ (req.dummyCols _ member right),
        fun e => by have := req.contained _ e; grind⟩
    · simp only [q,Bool.not_true] at left right
      simp only [tip,ParityShieldPort.bud,q,↓reduceIte]
      exact ⟨List.mem_append_left _ (req.dummyRows _ member left),
        fun e => by have := req.contained _ e; grind⟩
  · have l : price (post z h) X = price (fun i => -unsigned z h i) X := by
      refine congrArg List.sum (List.map_congr_left ?_)
      intro i hi
      exact if_pos (req.postRows hi)
    have r : price (post z h) Y = price (unsigned z h) Y := by
      refine congrArg List.sum (List.map_congr_left ?_)
      intro i hi
      exact if_neg (disjoint z (req.postCols hi))
    rw [gap,price_append,l,r,paid]
    grind

#print axioms ordinary
#print axioms formula
#print axioms endpoints
#print axioms build
end ParityInvariantWitness
