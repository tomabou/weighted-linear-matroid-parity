import BoardRawRestore
/-!
All resident child labels are read on the unsplit pre-release board.
The executable arm and its orientation do not occur in the catalogue.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

open ForestChain RebuildRep

structure Child (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat) (q : Tiles)
    (sc : Scalars P) (a : Roster) (l : Nat) : Prop where
  apart : a.stem ∉ a.ports
  active : ∃ i, i ∈ a.ports
  site : ∀ i, a.site i → i ∈ b.w.panel ∧ b.w.S k i = true ∧ i ≠ tip b.w k ∧ q.key i = l
  node : ∃ n : Node Nat s.desk.s.ls
      (fun j => s.desk.s.Own (s.desk.s.g.block (bud b.w k)) j ∧ q.key (2*j) = l),
    (∀ i, n.live i ↔ i ∈ a.ports) ∧ n.Normal s.desk.s.sign ∧
      n.Price sc (BoardHeight.h b) (-BoardHeight.h b a.stem)

namespace Calibration
variable (u : Calibration s b k r g m sc δ) {a : Roster} {l width : Nat}
local notation "A" => (Log.spread (s.before b δ) b k m δ q p width)
local notation "D" => (bud b.w k)
include u

theorem child (v : Child s b k q sc a l) :
    (A).desk.Resting sc a (s.offset+l) := by
  refine ⟨v.apart,v.active,?_,?_⟩
  · intro i site
    obtain ⟨mi,yes,nt,key⟩ := v.site _ site
    have nb : i ≠ D := by
      intro eq
      rw [eq,(RebuildMove.sides m).2] at yes
      contradiction
    have stay : i ∈ (retired b k m).w.panel := by
      apply clean u.br.toExt mi
      · change i ≠ (b.w.t k).1
        unfold tip at nt;unfold bud at nb
        split at nt <;> split at nb <;> grind only
      change i ≠ (b.w.t k).2
      unfold tip at nt;unfold bud at nb
      split at nt <;> split at nb <;> grind only
    refine ⟨(u.priced.axes (e:=g) (p:=r)).mem_iff.mpr stay,?_⟩
    rw [Log.splitKey,ite_eq_left (u.priced.neg.block _ mi yes),key]
    rfl
  obtain ⟨n,eq,norm,price⟩ := v.node
  have sub : ∀ i, (s.desk.s.Own (s.desk.s.g.block D) i ∧ q.key (2*i) = l) →
      (A).desk.s.Own (s.offset+l) i := by
    intro i h
    change (if s.desk.s.owner i = s.desk.s.g.block D then s.offset+q.key (2*i)
      else s.desk.s.owner i) = s.offset+l
    unfold Book.Own at h
    rw [ite_eq_left h.1,h.2]
  have normal : ∀ i, n.live i →
      Good (A).desk.s.ls (A).desk.s.sign ((A).desk.s.Own (s.offset+l)) (n.tag i) :=
    fun i mem => (norm _ mem).weaken sub
  let z : Node Nat (A).desk.s.ls ((A).desk.s.Own (s.offset+l)) :=
    ⟨n.live,n.tag,fun i mem => (normal i mem).foot,n.sep⟩
  refine ⟨z,eq,normal,?_⟩
  intro i mi
  have raw : (A).desk.s.g.h = BoardHeight.h b := by
    rw [Log.tintSpread]
    rfl
  rw [raw]
  exact price i mi

#print axioms child

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P]

theorem restoreIf (good : ParentReady b k) (lay : Inside q G b k g) (rig : Rigid q G b)
    (geo : Intact s b k q) (f : Faces q b.M pool)
    (kids : ∀ l ∈ q.units, Child s b k q sc (pool l) l)
    (names : Log.mustFold (s.reopen b k m δ q pool g r).desk
      (orient b k r g (q.mate q.t) m).2 r = true → s.FreePair t d) :
    Restored s (s.restore b k m δ q pool g r t d) sc δ
      (s.remaining b k m q (itinerary q b k g r m)) := by
  have h := u.priced.thread good lay f
  have state := h.partialState u.priced lay good geo f (fun i m => u.child (kids _ m))
  exact u.finishIf lay h good (lay.sequence f) state rig names

#print axioms restoreIf
end Calibration
end BoardCalendar
