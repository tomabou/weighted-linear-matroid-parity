import BoardOpenCorner
/-!
One exposed pair is reattached by the actual oriented Schur chart.
The transient state between losing the parent and reattaching its
children is only a ledger state, not a fictitious live forest. Where
the two gate contacts coincide we *execute* a fresh unary contraction.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual RebuildDropDual
open ForestLine (Touch)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk.Unsealed (directCut)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

namespace Log
def patch (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (e p r : Nat) (δ : Lex P) :=
  let old := s.tick δ
  let q := old.expand b k m old.desk.s.g.block old.desk.s.owner
  (q.wake ⟨e,[p]⟩ r e).rebind (openOne s b k m e p δ)

def mustFold [DecidableEq F] [DecidableEq P] (a : Desk F P) (p r : Nat) :=
  decide (a.s.g.h r + a.s.g.h p = 0 ∧ (a.shelf.M r p ≠ 0 ∨ a.shelf.M p r ≠ 0))

def returnPair [DecidableEq F] [DecidableEq P] (s : Log F P)
    (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (e p r : Nat) (δ : Lex P) (t d : Nat) :=
  let q := s.patch b k m e p r δ
  if mustFold q.desk p r then q.fold (directCut r p) t d else q
end Log

namespace Break
variable (a : Break s b k r g m sc δ)
  (arm : Relay s b k r e p m δ)
include a arm

theorem patchHistory (co : Coherent b.w b.cs) (sealOK : Seal b k) :
    History sc (s.tick δ) (s.patch b k m e p r δ) := by
  let old := s.tick δ
  let q := old.expand b k m old.desk.s.g.block old.desk.s.owner
  obtain ⟨n,bn⟩ := a.oldNegative
  have first : History sc old q :=
    .drop m _ _ a.chart.charted a.valid co sealOK a.br.zero a.part n bn
  have center : old.desk.s.g.block e = old.desk.s.g.block (bud b.w k) := (a.port arm).input
  have no : ∀ i, q.desk.s.g.role i = .plus →
      q.desk.s.g.block i ≠ q.desk.s.g.block e := by
    intro i
    simp [q,Log.expand,Log.enter,center]
    split <;> simp_all
  refine .thenDo first (.thenDo (.reattach ⟨e,[p]⟩ r e no)
    (.layout (List.Perm.refl _) (List.Perm.refl _) ?_ (fun _ _ => rfl)))
  intro i _
  change (old.desk.s.lace (bud b.w k) e p).g.role i = _
  simp [q,Book.lace,Log.wake,Log.expand,Log.enter,Desk.wake,Book.wake,Roster.send,center]
  split <;> simp_all

theorem exactTest [DecidableEq F] [DecidableEq P] :
    Log.mustFold (s.patch b k m e p r δ).desk p r = true ↔
    (openOne s b k m e p δ).Direct p r := by
  have l := a.port arm
  unfold Log.mustFold
  rw [decide_eq_true_eq]
  refine ⟨fun h => ⟨l.plus,?_,h.1,h.2⟩,fun h => ⟨h.tie,h.hit⟩⟩
  change ((s.desk.bump δ).s.lace (bud b.w k) e p).prev
    ((s.desk.bump δ).s.g.block p) = some r
  rw [l.output]
  exact l.next

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] [DecidableEq F]
theorem returned (pick : SafeChoice b k r g e p m)
    (co : Coherent b.w b.cs) (sealOK : Seal b k)
    (fresh : (openOne s b k m e p δ).shelf.Fresh ((openOne s b k m e p δ).tag (directCut r p) t d))
    (nt : (s.patch b k m e p r δ).used t = false)
    (nd : (s.patch b k m e p r δ).used d = false) :
    let z := s.returnPair b k m e p r δ t d
    History sc (s.tick δ) z ∧ z.desk.LiveState sc := by
  have first := a.patchHistory arm co sealOK
  unfold Log.returnPair
  dsimp only
  split
  next yes =>
    have v := a.unsealed arm pick
    have direct := (a.exactTest arm).mp yes
    have plan := v.book.plan rfl rfl (v.unary direct) (v.free fresh)
    exact ⟨.thenDo first (.contract v.book plan fresh nt nd),(v.recover direct fresh).1⟩
  next no => exact ⟨first,a.clear arm pick (mt (a.exactTest arm).mpr no)⟩

#print axioms patchHistory
#print axioms exactTest
#print axioms returned
end Break
end BoardCalendar
