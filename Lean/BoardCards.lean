import BoardOtherwise
/-!
Restore all support/tag cards. Roster cards of the previously dormant
direct children are the local inputs. No active card or direction of
the post-state is supplied, and no reordering of the charge digits
is performed.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u off y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Log
def Cards (s : Log F P) (sc : Scalars P) :=
  ∀ i, s.desk.s.g.role i = .plus → s.desk.s.Card sc (s.desk.s.g.block i)

theorem Cards.wakeStep {w : Roster} (h : s.Cards sc) (hit : s.desk.Discovery r i)
    (rest : s.desk.Resting sc w (s.desk.s.g.block i)) (eligible : w.site i) :
    (s.wake w r i).Cards sc := by
  intro x plus
  change (s.desk.s.wake w r i).Card sc (s.desk.s.g.block x)
  by_cases eq : s.desk.s.g.block x = s.desk.s.g.block i
  · rw [eq];exact hit.newCard rest eligible
  have old := (Desk.Discovery.off (a:=s.desk) (p:=w) (x:=r) eq).1.symm.trans plus
  exact Desk.Discovery.outsideCard (a:=s.desk) eq (h x old)

theorem Cards.after {arc : Nat → Nat → Prop} (layout : q.Layout G)
    (path : Route (Driven q pool) arc e p xs) (h : s.Cards sc)
    (n : s.Named q off) (go : Authorized q pool s r xs)
    (ready : ∀ l ∈ q.units, s.desk.Resting sc (pool l) (off+l)) :
    (cascade q pool s r xs).Cards sc := by
  have one : ∀ (i j r : Nat) (s : Log F P), s.Cards sc → s.Named q off →
      (∀ l ∈ q.units, s.desk.Resting sc (pool l) (off+l)) →
      Driven q pool i j → s.desk.Discovery r i →
      (s.wake (pool (q.key i)) r i).Cards sc := by
    intro i j r z old names localReady v hit
    have placed := (DrivenLoc layout names v).1
    have usable := localReady _ v.1.2.1
    apply old.wakeStep hit
    · rw [placed];exact usable
    exact (v.release usable.apart).1
  induction path generalizing s r with
  | @one i j v => exact one i j r s h n ready v go.1
  | @step i j l w tail v _ _ ih =>
    exact ih (s:=s.wake (pool (q.key i)) r i) (r:=j) (one i j r s h n ready v go.1) n go.2 (fun l m => let u := ready l m; ⟨u.apart,u.active,u.live,u.node⟩)

end Log

namespace Break
variable (a : Break s b k r g m sc δ) {width : Nat}
include a
local notation "U" => (s.spread b k m δ q p width)
local notation "D" => (bud b.w k)

theorem spreadCards (arm : Relay s b k r e p m δ) :
    (U).Cards sc := by
  intro x plus
  rw [Log.splitRole] at plus
  have away : s.desk.s.g.block x ≠ s.desk.s.g.block D := by
    intro h; rw [ite_eq_left h] at plus; contradiction
  rw [ite_eq_right away] at plus
  rw [Log.splitKey,ite_eq_right away]
  let l := s.desk.s.g.block x
  let z := (U).desk.s
  have lower : ∀ j, l ≠ s.offset+j := fun j => Log.smallerBlock j (a.old.live plus)
  have no : l ≠ s.desk.s.g.block D := away
  have old (i : Nat) : (z.At l i ↔ ((s.desk.bump δ).s).At l i) ∧ (z.Exposed l i ↔ ((s.desk.bump δ).s).Exposed l i) := by
    have key : z.g.block i = if s.desk.s.g.block i = s.desk.s.g.block D then s.offset + q.key i
        else s.desk.s.g.block i := rfl
    have role : z.g.role i = if s.desk.s.g.block i = s.desk.s.g.block D then .idle
        else s.desk.s.g.role i := rfl
    have cand : z.candidate i = if s.desk.s.g.block i = s.desk.s.g.block D then false
        else s.desk.s.candidate i := rfl
    change ((z.g.role i = .plus ∧ z.g.block i = l) ↔ s.desk.s.g.role i = .plus ∧
      s.desk.s.g.block i = l) ∧ ((z.candidate i = true ∧ z.g.block i = l) ↔
      s.desk.s.candidate i = true ∧ s.desk.s.g.block i = l)
    rw [key,role,cand]
    split
    next eq => simp [eq,no.symm,(lower _).symm]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have sub : ∀ i, ((s.desk.bump δ).s).Own l i → z.Own l i := by
    intro i owns
    change s.desk.s.owner i = l at owns
    change (if s.desk.s.owner i = s.desk.s.g.block D then _ else s.desk.s.owner i) = l
    rw [owns,ite_eq_right no]
  have none : z.prev l ≠ none ↔ ((s.desk.bump δ).s).prev l ≠ none := by
    change (((s.desk.bump δ).s).prev l).map (Book.reroute D p) ≠ none ↔ _
    simp
  have gate : z.gate l = ((s.desk.bump δ).s).gate l := rfl
  have origin : z.input (z.prev l) = ((s.desk.bump δ).s).input (((s.desk.bump δ).s).prev l) := by
    change z.input ((((s.desk.bump δ).s).prev l).map (Book.reroute D p)) = _
    cases ((s.desk.bump δ).s).prev l with
    | none => rfl
    | some i => exact ((a.port arm).name i).2
  change z.Card sc l
  rcases a.current.book.card x plus with ⟨n,v⟩|⟨b0,n,v⟩
  · refine .inl ⟨n.region sub,?_,?_,?_,?_⟩
    · exact fun i => (v.names i).trans (old i).1.symm
    · intro i; rw [(old i).2,none,gate];exact v.ports i
    · exact n.regionPrice sub v.price (fun _ _ => rfl) origin
    exact fun q => n.regionNormal sub (v.normal (none.mp q))
  refine .inr ⟨b0,n.region sub,none.mpr v.parent,?_,?_,v.stem,?_,?_,n.regionNormal sub v.normal⟩
  · exact fun i => (old i).1.trans (v.names i)
  · exact fun i => (old i).2.trans (v.ports i)
  · exact v.entry
  exact n.regionPrice sub v.price (fun _ _ => rfl) rfl

end Break

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
include h a lay

theorem catalogue (f : Faces q b.M pool)
    (rest : ∀ l ∈ q.units, (s.spread b k m δ q p xs.length).desk.Resting sc (pool l) (s.offset+l)) :
    (s.openArm b k m δ q pool r p xs).desk.s.Catalogue sc := by
  refine ⟨Log.Cards.after lay.layout h.route (a.spreadCards h.arm) (a.named lay) h.proof rest,?_⟩
  intro i x sender prev
  obtain ⟨p,d,m,_,t⟩ := h.wired a lay f sender _ prev
  exact ⟨p,d,m,t⟩

#print axioms Log.Cards.after
#print axioms Break.spreadCards
#print axioms catalogue
end Thread
end BoardCalendar
