import ForestTransport

/-!
Appendix F §5. A segment is traversed from either end: forward
candidates use a nonempty prefix of old units; backward candidates
use a nonempty suffix.  This file proves the gluing operation on these
segments. Its inputs concern only two existing pieces, disjoint real
lines and axes, and the tight edge at the join.  No global collision
or prefix/suffix uniqueness hypothesis is required at the new segment.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute
variable {X D P : Type} {ls : List D} {σ : D → Int} {A B C : D → Prop}

def Apart (A B : D → Prop) := ∀ i, A i → B i → False

theorem Apart.flip (h : Apart A B) : Apart B A := fun i a b => h i b a

/-- The normal-line coefficient is fixed whenever the line occurs. -/
structure Good (ls : List D) (σ : D → Int) (A : D → Prop) (f : D → Int) : Prop where
  live : ∃ i, f i ≠ 0
  used : ∀ i, f i ≠ 0 → A i ∧ i ∈ ls ∧ f i = σ i
  small : ParityRoute.small f

#print axioms Apart.flip

namespace Good
variable {f g p q : D → Int}

theorem zero (h : Good ls σ A f) {i : D} (no : ¬A i) : f i = 0 :=
  Classical.byContradiction (fun ne => no (h.used i ne).1)

theorem off (h : Good ls σ A f) (ab : Apart A B) {i : D} (hi : B i) :
    f i = 0 := h.zero (fun a => ab i a hi)

theorem weaken (h : Good ls σ A f) (sub : ∀ i, A i → C i) : Good ls σ C f :=
  ⟨h.live, fun i ne => ⟨sub i (h.used i ne).1,(h.used i ne).2⟩,h.small⟩

theorem join (h : Good ls σ A f) (k : Good ls σ B g) (ab : Apart A B)
    (sub : ∀ i, A i ∨ B i → C i) : Good ls σ C (fun i => f i + g i) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := h.live
    exact ⟨i,by rw [k.off ab.flip (h.used i hi).1,Int.add_zero]; exact hi⟩
  · intro i nz
    by_cases ai : A i
    · rw [k.off ab.flip ai,Int.add_zero] at nz ⊢
      exact ⟨sub _ (.inl ai),(h.used _ nz).2⟩
    rw [h.zero ai,Int.zero_add] at nz ⊢
    exact ⟨sub _ (.inr (k.used _ nz).1),(k.used _ nz).2⟩
  · intro i
    change -2 ≤ f i + g i ∧ f i + g i ≤ 2
    by_cases ai : A i
    · rw [k.off ab.flip ai,Int.add_zero]; exact h.small i
    rw [h.zero ai,Int.zero_add]; exact k.small i

theorem distinct (h : Good ls σ A f) (k : Good ls σ B g)
    (ab : Apart A B) (eq : ∀ i, f i = g i) : False := by
  obtain ⟨i,hi⟩ := h.live
  exact hi ((eq _).trans (k.off ab.flip (h.used _ hi).1))

theorem short (h : Good ls σ A f) (l : Good ls σ A p) (k : Good ls σ B g)
    (ab : Apart A B) (eq : ∀ i, f i = p i + g i) : False := by
  obtain ⟨i,hi⟩ := k.live
  have bi := (k.used _ hi).1
  have e := eq i
  rw [h.off ab bi,l.off ab bi,Int.zero_add] at e
  exact hi e.symm

theorem split (h : Good ls σ A f) (k : Good ls σ B g)
    (l : Good ls σ A p) (m : Good ls σ B q)
    (ab : Apart A B) (eq : ∀ i, f i + g i = p i + q i) :
    (∀ i, f i = p i) ∧ (∀ i, g i = q i) := by
  constructor <;> intro i <;> have e := eq i <;> by_cases ai : A i
  · rw [k.off ab.flip ai,m.off ab.flip ai] at e; omega
  · rw [h.zero ai,l.zero ai]
  · rw [k.off ab.flip ai,m.off ab.flip ai]
  · rw [h.zero ai,l.zero ai] at e; omega
#print axioms zero
#print axioms off
#print axioms weaken
#print axioms join
#print axioms distinct
#print axioms short
#print axioms split

end Good

structure Ray (X : Type) (ls : List D) (σ : D → Int) (A : D → Prop) where
  live : X → Prop
  last : X
  terminal : live last
  tag : X → D → Int
  good : ∀ x, live x → Good ls σ A (tag x)
  sep : ∀ x y, live x → live y → (∀ i, tag x i = tag y i) → x = y

namespace Ray
variable (a : Ray X ls σ A) (b : Ray X ls σ B)
variable (ab : Apart A B) (xy : Apart a.live b.live)
variable (sub : ∀ i, A i ∨ B i → C i)
open Classical in
noncomputable def follow (x : X) (i : D) :=
  if a.live x then a.tag x i else a.tag a.last i + b.tag x i

theorem first {x : X} (hx : a.live x) (i : D) : a.follow b x i = a.tag x i := by
  simp only [follow,ite_eq_left hx]

include xy in
theorem second {x : X} (hx : b.live x) (i : D) :
    a.follow b x i = a.tag a.last i + b.tag x i := by
  simp only [follow,ite_eq_right (show ¬a.live x from fun h => xy _ h hx)]

noncomputable def join (ab : Apart A B) (xy : Apart a.live b.live)
    (sub : ∀ i, A i ∨ B i → C i) : Ray X ls σ C where
  live x := a.live x ∨ b.live x
  last := b.last
  terminal := .inr b.terminal
  tag := a.follow b
  good := by
    rintro x (hx|hx)
    · rw [funext (a.first b hx)]
      exact (a.good _ hx).weaken (fun i hi => sub i (.inl hi))
    rw [funext (a.second b xy hx)]
    exact (a.good _ a.terminal).join (b.good _ hx) ab sub
  sep := by
    rintro x y (hx|hx) (hy|hy) eq
    · exact a.sep _ _ hx hy (fun i => (a.first b hx i).symm.trans
        ((eq i).trans (a.first b hy i)))
    · exact ((a.good _ hx).short (a.good _ a.terminal) (b.good _ hy) ab
        (fun i => (a.first b hx i).symm.trans ((eq i).trans (a.second b xy hy i)))).elim
    · exact ((a.good _ hy).short (a.good _ a.terminal) (b.good _ hx) ab
        (fun i => (a.first b hy i).symm.trans ((eq i).symm.trans (a.second b xy hx i)))).elim
    · apply b.sep _ _ hx hy
      intro i
      have e := eq i
      rw [a.second b xy hx,a.second b xy hy] at e
      omega

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P}
def Price (sc : Scalars P) (h : X → Lex P) (left : X) :=
  ∀ x, a.live x → Enc sc (h x + h left) (code (a.tag x) ls)

theorem carry {l r : X} (p : a.Price sc h l) (q : b.Price sc h r)
    (e : h a.last + h r = 0) : (a.join b ab xy sub).Price sc h l := by
  rintro x (hx|hx)
  · change Enc sc _ (code (a.follow b x) _)
    rw [funext (a.first b hx)]
    exact p x hx
  change Enc sc _ (code (a.follow b x) _)
  rw [ParityChain.code_add _ _ (a.tag a.last) (b.tag x) (fun i _ => a.second b xy hx i)]
  have eq := ParityPriceRead.add sc (p _ a.terminal) (q _ hx)
  rw [show h a.last + h l + (h x + h r) = h x + h l by grind] at eq
  exact eq
#print axioms first
#print axioms second
#print axioms carry

end Ray

/-- The two rays share precisely one possible tag: the whole segment. -/
structure Segment (X : Type) (ls : List D) (σ : D → Int) (A : D → Prop) where
  f : Ray X ls σ A
  b : Ray X ls σ A
  opposed : Apart f.live b.live
  across : ∀ x y, f.live x → b.live y →
    (∀ i, f.tag x i = b.tag y i) → x = f.last ∧ y = b.last

namespace Segment
variable (a : Segment X ls σ A) (b : Segment X ls σ B)
def point (x : X) := a.f.live x ∨ a.b.live x

theorem fapart (dis : Apart a.point b.point) : Apart a.f.live b.f.live :=
  fun i x y => dis i (.inl x) (.inl y)

theorem bapart (dis : Apart a.point b.point) : Apart b.b.live a.b.live :=
  fun i x y => dis i (.inr y) (.inr x)

/-- A join carries both directions.  At a meeting the second arm
is oriented in reverse order. -/
noncomputable def join (ab : Apart A B) (dis : Apart a.point b.point) :
    Segment X ls σ (fun i => A i ∨ B i) where
  f := a.f.join b.f ab (a.fapart b dis) (fun _ h => h)
  b := b.b.join a.b ab.flip (a.bapart b dis) (fun _ h => h.symm)
  opposed := by
    rintro x (ha|hb) (hb'|ha')
    · exact dis _ (.inl ha) (.inr hb')
    · exact a.opposed x ha ha'
    · exact b.opposed x hb hb'
    · exact dis _ (.inr ha') (.inl hb)
  across := by
    rintro x y (ha|hb) (hb'|ha') eq
    · exact ((a.f.good _ ha).distinct (b.b.good _ hb') ab (fun i =>
        (a.f.first b.f ha i).symm.trans ((eq i).trans (b.b.first a.b hb' i)))).elim
    · apply False.elim
      apply (a.f.good _ ha).short (a.b.good _ ha') (b.b.good _ b.b.terminal) ab
      intro i
      exact (a.f.first b.f ha i).symm.trans ((eq i).trans
        ((b.b.second a.b (a.bapart b dis) ha' i).trans (Int.add_comm _ _)))
    · apply False.elim
      apply (b.b.good _ hb').short (b.f.good _ hb) (a.f.good _ a.f.terminal) ab.flip
      intro i
      exact (b.b.first a.b hb' i).symm.trans ((eq i).symm.trans
        ((a.f.second b.f (a.fapart b dis) hb i).trans (Int.add_comm _ _)))
    · have both := (a.f.good _ a.f.terminal).split (b.f.good _ hb)
        (a.b.good _ ha') (b.b.good _ b.b.terminal) ab (fun i =>
          (a.f.second b.f (a.fapart b dis) hb i).symm.trans ((eq i).trans
            ((b.b.second a.b (a.bapart b dis) ha' i).trans (Int.add_comm _ _))))
      exact ⟨(b.across _ _ hb b.b.terminal both.2).1,
        (a.across _ _ a.f.terminal ha' both.1).2⟩

def reverse : Segment X ls σ A where
  f := a.b
  b := a.f
  opposed := a.opposed.flip
  across := by
    intro x y hx hy eq
    exact (a.across y x hy hx (fun i => (eq i).symm)).symm

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P}

def Price (sc : Scalars P) (h : X → Lex P) :=
  a.f.Price sc h a.b.last ∧ a.b.Price sc h a.f.last

theorem reversePrice (p : a.Price sc h) : a.reverse.Price sc h := p.symm

theorem carry (ab : Apart A B) (dis : Apart a.point b.point)
    (p : a.Price sc h) (q : b.Price sc h) (e : h a.f.last + h b.b.last = 0) :
    (a.join b ab dis).Price sc h :=
  ⟨a.f.carry b.f ab (a.fapart b dis) (fun _ h => h) p.1 q.1 e,
    b.b.carry a.b ab.flip (a.bapart b dis) (fun _ h => h.symm) q.2 p.2 (by rwa [AddCommMonoid.add_comm])⟩
#print axioms fapart
#print axioms bapart
#print axioms reversePrice
#print axioms carry

end Segment
end ForestChain
