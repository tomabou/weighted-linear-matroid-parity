import ForestTrace

/-!
For every re-scan prefix: all senders are actual axes, auxiliary height
is injective, no two senders of different units meet, and no sender
sees both ends of an idle line. The last assertion uses a virtual
one-step extension and is not a scan-policy precondition.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

namespace Post
variable {q : Post w} {S : Nat → Prop} {L : List Nat}

structure Safe (q : Post w) (S : Nat → Prop) (L : List Nat) : Prop where
  axes : ∀ x, S x → x/2 ∈ ids u ∧ x/2 ∉ L
  distinct : ∀ x y, S x → S y → (z.h x).aux = (z.h y).aux → x = y
  clear : ∀ x y, S x → S y → ¬q.same x y → ¬q.tightEdge x y
  single : ∀ x g, S x → g/2 ∈ L → q.tightEdge x g → ¬q.tightEdge x (mate g)

structure Closed (q : Post w) (S : Nat → Prop) (L : List Nat) : Prop extends Safe q S L where
  done : ∀ x g, S x → g/2 ∈ L → ¬q.tightEdge x g

theorem passive (run : q.Reach S L) :
    ∀ k ∈ L, k ∈ ids u ∧ ¬q.lines k := by
  induction run with
  | start =>
    intro k hk
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hk
    obtain ⟨norm,none⟩ := _root_.of_decide_eq_true ok
    refine ⟨mem,?_⟩
    intro h
    have a := (q.reached k h).2
    grind
  | add _ _ _ _ ih => exact fun i hi => ih i (List.erase_subset hi)

theorem active (run : q.Reach S L) : ∀ x, S x → x/2 ∈ ids u ∧ x/2 ∉ L := by
  induction run with
  | start =>
    rintro x (hx|hx)
    · have used := ((q.exactLive x).mp hx).1
      exact ⟨(q.reached _ used).1,fun h => (passive (Reach.start (q:=q)) _ h).2 used⟩
    obtain ⟨mem,a⟩ := (plus u t.B z.h z.forest x).mp hx
    refine ⟨mem,?_⟩
    intro bad
    obtain ⟨norm,none⟩ := _root_.of_decide_eq_true (List.mem_filter.mp bad).2
    grind
  | @add S L x g prev _ hg _ ih =>
    rintro y (hy|hy)
    · exact ⟨(ih _ hy).1,fun m => (ih _ hy).2 (List.erase_subset m)⟩
    subst y
    rw [(partner g).1]
    obtain ⟨m⟩ := q.model prev
    exact ⟨(passive prev _ hg).1,fun h => (m.nodup.mem_erase_iff.mp h).1 rfl⟩

theorem noPair (v : ParityPriceEvent.Valid u sc t) (run : q.Reach S L)
    {x y : Nat} (sx : S x) (sy : S y) (ne : ¬q.same x y) : ¬q.tightEdge x y := by
  obtain ⟨m⟩ := q.model run
  obtain ⟨i,hi⟩ := m.visible x sx
  obtain ⟨j,hj⟩ := m.visible y sy
  subst x; subst y
  intro edge
  have neq : m.tree.unit i ≠ m.tree.unit j := fun h => ne (m.classed _ _ h)
  exact m.watch.noSecond (q.erased v) neq edge.2 edge.1

theorem noDouble (v : ParityPriceEvent.Valid u sc t) (run : q.Reach S L)
    {x g : Nat} (sx : S x) (ng : g/2 ∈ L) (hit : q.tightEdge x g) :
    ¬q.tightEdge x (mate g) := by
  have after := Reach.add run sx ng hit
  refine noPair v after (.inl sx) (.inr rfl) ?_
  rw [same,(partner g).1]
  rintro (e|h)
  · exact (active run x sx).2 (e.symm ▸ ng)
  exact (passive run _ ng).2 h.2

theorem safe (v : ParityPriceEvent.Valid u sc t) (run : q.Reach S L) : Safe q S L := by
  refine ⟨active run,?_,fun _ _ => noPair v run,fun _ _ => noDouble v run⟩
  intro x y hx hy eq
  obtain ⟨m⟩ := q.model run
  obtain ⟨i,hi⟩ := m.visible x hx
  obtain ⟨j,hj⟩ := m.visible y hy
  subst x; subst y
  exact congrArg m.addr (m.watch.distinct eq)
#print axioms passive
#print axioms active
#print axioms noPair
#print axioms noDouble
#print axioms safe

end Post
end ForestLine
