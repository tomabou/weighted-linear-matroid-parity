import BoardPulse
import BoardNoSquare
/-!
Classification of tagged incoming links. The sole new external entry
is r→e. The internal links use paired ports of the old BR4 matching;
the remaining links are the old exterior links after redirecting d.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u level l x y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def Along (q : Tiles) (G : ParityBR.Graph Nat) (pool : Nat → Roster)
    (g e p : Nat) (xs : Legs) :=
  Route (Driven q pool) (q.Join G) e p xs ∧
    ((e = g ∧ p = q.mate q.t) ∨ (e = q.mate q.t ∧ p = g))

omit [LE P] in
theorem Inside.sequence [DecidableEq F] (u : Inside q G b k g) (f : Faces q b.M pool) :
    let z := orient b k r g (q.mate q.t) m
    Along q G pool g z.1 z.2 (itinerary q b k g r m) := by
  unfold orient itinerary
  dsimp only
  split
  · have pat := u.entered f
    rw [u.gate] at pat
    exact ⟨pat,.inl ⟨rfl,rfl⟩⟩
  · have pat := u.turned f
    rw [u.gate] at pat
    exact ⟨pat,.inr ⟨rfl,rfl⟩⟩

omit [Field F] [IntModule P] [LE P] in
theorem Log.Packed.source {arc : Nat → Nat → Prop}
    (rt : Route (Driven q pool) arc e p xs)
    (h : z.Packed q pool r level xs) (mem : (i,j) ∈ xs)
    (pa : z.desk.s.prev (z.desk.s.g.block i) = some y) :
    z.desk.s.gate (z.desk.s.g.block i) = i ∧ ((y = r ∧ i = e) ∨ arc y i) := by
  induction rt generalizing r level with
  | one _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨h.1.input,.inl ⟨Option.some.inj (pa.symm.trans h.1.parent),rfl⟩⟩
  | step v edge path ih =>
    rcases List.mem_cons.mp mem with eq|inTail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨h.1.input,.inl ⟨Option.some.inj (pa.symm.trans h.1.parent),rfl⟩⟩
    obtain ⟨gate,⟨rfl,rfl⟩|via⟩ := ih h.2 inTail
    · exact ⟨gate,.inr edge⟩
    exact ⟨gate,.inr via⟩

inductive Feed (s : Log F P) (q : Tiles) (G : ParityBR.Graph Nat)
    (d r e p : Nat) (δ : Lex P) : Nat → Nat → Prop
  | entry : Feed s q G d r e p δ r e
  | inside {i j : Nat} (edge : q.Join G i j) : Feed s q G d r e p δ i j
  | remote {y j : Nat} (wire : Exterior s d y j δ) : Feed s q G d r e p δ (Book.reroute d p y) j

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "D" => (bud b.w k)
include h a lay

theorem source (seq : Along q G pool g e p xs)
    (send : (Z).desk.s.g.role i = .plus)
    (pa : (Z).desk.s.prev ((Z).desk.s.g.block i) = some y) :
    Feed s q G D r e p δ y ((Z).desk.s.entry i) := by
  unfold Book.entry
  by_cases hit : (Z).Hit xs i
  · obtain ⟨x,w,mem,eq⟩ := hit
    rw [eq] at pa ⊢
    obtain ⟨gate,d⟩ := Log.Packed.source seq.1 h.placed mem pa
    rw [gate]
    rcases d with ⟨rfl,rfl⟩|edge
    · exact .entry
    exact .inside edge
  obtain ⟨old,off⟩ := h.prior a lay hit send
  have info := h.exterior a lay (a.old.live old) off
  rw [info.1,info.2.2.2.1]
  rw [info.1,info.2.2.2.2.1] at pa
  obtain ⟨u,prior,rfl⟩ := Option.map_eq_some_iff.mp pa
  obtain ⟨_,same,_⟩ := a.old.receives old prior
  obtain ⟨leader,_,_,tie⟩ := a.current.book.parent _ _ old prior
  exact .remote ⟨fun e => off (same.symm.trans e),receiverMinus a.old old prior,leader,tie⟩

theorem starts : (Z).desk.s.g.role r = .plus := by
  have lead := (a.port h.arm).leader
  exact (h.exterior a lay (a.old.live lead.1) lead.2).2.1.trans lead.1

omit lay in
theorem last : (Z).desk.s.g.block p = s.offset + q.key p := by
  have addr : s.desk.s.g.block p = s.desk.s.g.block D := (a.port h.arm).output
  rw [status,ite_eq_left addr]

theorem outside : (Z).desk.s.g.block r ≠ (Z).desk.s.g.block p := by
  have lead := (a.port h.arm).leader
  rw [(h.exterior a lay (a.old.live lead.1) lead.2).1,h.last a]
  exact Log.smallerBlock _ (a.old.live lead.1)

#print axioms source
#print axioms starts
#print axioms outside
end Thread
end BoardCalendar
