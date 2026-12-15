import ForestAnchored
import ForestChronicle

/-!
Arbitrary positive dials and attachments before the next merge or
augmentation. In particular the initial alarm need not remain tight.
Auxiliary-price sender injectivity and the Sidon property persist.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g a b : Nat}

  {c : Choice} {s : Pulse P}

def lifted (s : Pulse P) (x : Nat) : Lex P := s.h x + s.time

namespace Chronicle
variable (ch : q.Chronicle c s)
include ch

theorem anchored : Nonempty (Anchored q (send s) s.L (lifted s)) := by
  induction ch with
  | seed v h =>
    rw [startEq h]
    obtain ⟨m⟩ := Anchored.first (q.finish v).1
    refine m.move ?_
    intro i hi
    change z.h i = q.reduced i + 0
    rw [q.oldHeight (active (q.finish v).1 _ hi).1,AddCommMonoid.add_zero]
  | @dial s δ prev d ih =>
    obtain ⟨m⟩ := ih
    refine m.move ?_
    intro i hi
    have plus : q.duty (send s) s.L i = .plus := q.plusAt.mpr (.inl hi)
    change s.h i + s.time = ParityGuard.move (q.duty (send s) s.L i) (s.h i) δ + (s.time + δ)
    rw [plus,ParityGuard.move]
    grind
  | @attach s x g prev hit hg ih =>
    obtain ⟨m⟩ := ih
    rw [show send (Executable.attach s g) = (fun i => send s i ∨ i = mate g) by
      funext i; simp [send,Executable.attach,or_comm]]
    refine m.extend hit.live hg ?_
    rw [lifted,lifted,←prev.idleHeight hg,←prev.idleHeight (x:=mate g)
      (by rwa [(partner g).1])]
    have := hit.height
    grind

theorem senderDistinct (hx : x ∈ s.R) (hy : y ∈ s.R)
    (eq : (s.h x).aux = (s.h y).aux) : x = y := by
  obtain ⟨m⟩ := ch.anchored
  apply m.distinct hx hy
  change (s.h x).aux + s.time.aux = (s.h y).aux + s.time.aux
  rw [eq]

theorem sidon (hx : x ∈ s.R) (hy : y ∈ s.R) (ha : a ∈ s.R) (hb : b ∈ s.R)
    (l : q.between x y) (r : q.between a b)
    (eq : (s.h x).aux + (s.h y).aux = (s.h a).aux + (s.h b).aux) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨m⟩ := ch.anchored
  apply m.pair hx hy ha hb l r
  change ((s.h x).aux + s.time.aux) + ((s.h y).aux + s.time.aux) =
    ((s.h a).aux + s.time.aux) + ((s.h b).aux + s.time.aux)
  grind

theorem singleGate (l : q.Hit s x g) (r : q.Hit s y g) : x = y := by
  have eq : s.h x = s.h y := by
    have := l.height; have := r.height
    grind
  exact ch.senderDistinct l.live r.live (congrArg Lex.aux eq)

theorem singlePair (l : q.Hit s x y) (right : y ∈ s.R)
    (r : q.Hit s a b) (right' : b ∈ s.R) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  ch.sidon l.live right r.live right' l.different r.different
    (congrArg Lex.aux (l.height.trans r.height.symm))

#print axioms anchored
#print axioms senderDistinct
#print axioms sidon
#print axioms singleGate
#print axioms singlePair
end Chronicle
end ForestLine.Post
