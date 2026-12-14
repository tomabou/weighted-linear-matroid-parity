import ForestCalm

/-! Interface to the actual matrix operation and the existing
frontier budget. In particular, no inclusion between the old and
new sender sets in the backward direction is required, even for
a direct parent collision. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore ParityFrontierRound
variable {F P : Type} [IntModule P] [LE P] [LT P]
  [Field F]
  {s : Book P} {c : Cutout} {t d i j k r x y : Nat} {sc : Scalars P}
  {p q : Panel F (Lex P)} {u : Input F P} {A : List Nat}

def bind (s : Book P) (p : Panel F (Lex P)) : Book P :=
  { s with g := p.g, prev := p.units.prev, depth := p.units.depth }

def Covered (s : Book P) (p : Panel F (Lex P)) :=
  ∀ i, s.candidate i = true → i ∈ ParityExplore.axis p

omit [LT P] in
theorem Covered.free (a : s.Covered p)
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t d)) : (s.bind p).fresh t d :=
  ⟨Bool.eq_false_iff.mpr (fun e => fresh.1 (a t e)),
    Bool.eq_false_iff.mpr (fun e => fresh.2.1 (a d e)),fresh.2.2⟩

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem physically (a : s.Covered p) (h : (s.bind p).Catalogue sc)
    (v : Valid u p) (f : Fork p.units x y c) (diff : p.g.block x ≠ p.g.block y)
    (edge : p.graph.edge x y) (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t d)) :
    let w := (s.bind p).fold c t d
    w.Catalogue sc ∧ w.Calm ((Shelf.fromPanel p).applyClip (c.atPanel p t d)).M := by
  have eq := (externalEq v diff edge).2
  refine ⟨h.rotate rfl rfl f eq (a.free fresh),h.calm rfl rfl f diff eq (a.free fresh) ?_⟩
  intro r pr z keep
  exact f.erases v fresh pr (a z keep.1) keep.2.1

structure Lifted (s : Book P) (p q : Panel F (Lex P)) (c : Cutout) (t d : Nat) : Prop where
  fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t d)
  board : Shelf.fromPanel q = (Shelf.fromPanel p).applyClip (c.atPanel p t d)
  signs : q.g = ((s.bind p).fold c t d).g

#print axioms Covered.free
#print axioms physically

namespace Lifted
variable (l : s.Lifted p q c t d) (a : s.Covered p) (h : (s.bind p).Catalogue sc)

include l a h in
omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem regroup (f : Fork p.units x y c) (sub : A ⊆ ParityExplore.axis p) :
    Regroup A p q c := by
  have plan := h.plan rfl rfl f (a.free l.fresh)
  constructor
  · intro i m
    have off : ¬(i=t ∨ i=d) := _root_.not_or.mpr
      ⟨fun e => l.fresh.1 (e ▸ sub m),fun e => l.fresh.2.1 (e ▸ sub m)⟩
    rw [l.signs]
    simp only [fold,bind,ite_eq_right off]
  intro i m
  rw [l.signs]
  exact ⟨i,plan.retained h m,plan.oldKey (h.candidate m)⟩

variable [DecidableEq F] [DecidableEq P]
include l a h

theorem missed (v : Valid u p) (v' : Valid u q) (hit : meet p = some (x,y))
    (f : Fork p.units x y c) : meet q = none := by
  obtain ⟨st,edge,_⟩ := ParitySenderScan.found p.atlas p.dual (dis v) hit
  have quiet := (physically a h v f st.1 edge l.fresh).2
  unfold Calm at quiet
  rw [←l.board,←l.signs] at quiet
  apply (ParitySenderScan.missed q.atlas q.dual (dis v') v'.live).mpr
  intro i j strong actual
  obtain ⟨nz,eq⟩ := externalEq v' strong.1 actual
  exact quiet i j strong.2.1 strong.2.2 strong.1 eq nz

theorem drop (v : Valid u p) (v' : Valid u q) (hit : meet p = some (x,y))
    (f : Fork p.units x y c) (live : LandedBlocks A p)
    (sub : A ⊆ ParityExplore.axis p) (nd : A.Nodup) :
    budget q A < budget p A :=
  f.budget live (l.regroup a h f sub) v' nd hit (fun _ => l.missed a h v v' hit f)

#print axioms regroup
#print axioms missed
#print axioms drop

end Lifted
end ForestLine.Executable.Book
