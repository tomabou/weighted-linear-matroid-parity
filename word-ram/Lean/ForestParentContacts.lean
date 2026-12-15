import ForestMixed
/-!
# Parent contacts after an arbitrary common-root collision

An exterior parent contact can change only if its sender is one
of the two colliding endpoints, its opposite endpoint is the stem
of the whole contraction, and a further tight edge joins the two
old receivers. The argument uses nonnegative reduced slack only
across different blocks, never inside them.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityExplore ParitySenderTrack ParityGuard
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {u : Input F P} {p : Panel F Q} {x y i j a r s t b : Nat} {c : Cutout}

theorem touched (z : p.graph.edge i j) : Touch p.M i j := by
  rcases ((p.dual.edge _ _).mp z).1 with l|r
  · exact .inl l.2.2
  · exact .inr r.2.2

theorem wired (v : Valid u p) (z : Touch p.M i j) :
    ParityNonzero.edge p.M (X p) (Y p) i j := by
  rcases z with l|r
  · exact .inl ⟨(v.support i j l).1,(v.support i j l).2,l⟩
  · exact .inr ⟨(v.support j i r).1,(v.support j i r).2,r⟩

theorem oldGate (sa : p.g.role a = .plus)
    (pa : p.units.prev (p.g.block a) = some r) :
    p.g.block (p.atlas.gate a) = p.g.block a ∧
    Outside p.g r (p.atlas.gate a) ∧ p.graph.edge r (p.atlas.gate a) := by
  obtain ⟨m,edge,ok⟩ := p.atlas.input _ _ sa pa
  have eq := (ok _ m).1
  refine ⟨eq,?_,edge⟩
  intro e
  have lt := (p.units.parent _ _ sa pa).2
  rw [e,eq] at lt
  omega

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem slackAt (v : Valid u p) (out : Outside p.g i j) (z : Touch p.M i j) :
    0 ≤ p.g.h i + p.g.h j ∧ (p.graph.edge i j ↔ p.g.h i + p.g.h j = 0) := by
  have e := wired v z
  have le := p.dual.feasible _ _ e
  unfold X Y at e
  rw [p.dual.edge,and_iff_right e]
  rw [ParityProgressNext.separate (fun k hk h => Bool.eq_false_iff.mpr
      (fun b => out (v.confined k hk i j h b)))] at le ⊢
  rw [v.initial]
  unfold ParityProgressWitness.height
  grind

theorem crosses (v : Valid u p) (out : Outside p.g i j) (z : p.graph.edge i j) :
    p.g.h i + p.g.h j = 0 := (slackAt v out (touched z)).2.mp z

namespace Fork
variable (h : Fork p.units x y c)
include h

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem newBud (v : Valid u p) (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (pr : c.parent p.g.block p.units.prev = some s) :
    Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M s b := by
  have outside := (h.incoming pr).2.2
  have out : (c.atPanel p t b).inside s = false := by
    simp [Cutout.atPanel,Cutout.clip,outside]
  exact Shelf.parentBud (Shelf.valid v).2 fresh pr out (touched (h.neck pr).2.2)

/-- The only possible loss of an exterior entry occurs at a stem
which itself participates in the collision. -/
structure Exception (p : Panel F Q) (c : Cutout) (x y a r s : Nat) : Prop where
  pivot : c.parent p.g.block p.units.prev = some s
  inner : p.g.block r ∈ c.keys p.g.block
  collision : (s = x ∧ r = y) ∨ (s = y ∧ r = x)
  across : p.graph.edge (p.atlas.gate a) (p.atlas.gate c.neck)
  cross : p.graph.edge s r

variable [DecidableEq F] [DecidableEq Q]

theorem exceptional (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r)
    (bad : let M := ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M
           let g := p.atlas.gate a
           ¬ (M r g = p.M r g ∧ M g r = p.M g r)) :
    ∃ s, Exception p c x y a r s := by
  obtain ⟨gBlock,gOut,z⟩ := oldGate sa pa
  have old := touched z
  have ext : (c.atPanel p t b).inside (p.atlas.gate a) = false := by
    simp [Cutout.atPanel,Cutout.clip,gBlock,outside]
  have v0 := (Shelf.valid v).2
  have ⟨hi,hj⟩ := Shelf.places v0 old
  obtain ⟨s,pr,inside,between,outer⟩ := Shelf.mixed fresh hi hj ext bad
  have inner : p.g.block r ∈ c.keys p.g.block := (Shelf.inside fresh hi).mp inside
  have stem : c.parent p.g.block p.units.prev = some s := pr
  have ⟨ss,_,off⟩ := h.incoming stem
  have ⟨used,diff,gate⟩ := h.neck stem
  have ro : Outside p.g s r := fun e => off (e.symm ▸ inner)
  have go : Outside p.g (p.atlas.gate a) (p.atlas.gate c.neck) :=
    fun e => outside ((e.symm.trans gBlock) ▸ used)
  have front := slackAt v ro outer
  have back := slackAt v go between
  have c1 := crosses v gOut z
  have c2 := crosses v diff gate
  have tr : p.graph.edge s r := front.2.mpr (by
    have a' := front.1
    have b' := back.1
    grind)
  have tg : p.graph.edge (p.atlas.gate a) (p.atlas.gate c.neck) := back.2.mpr (by
    have a' := front.1
    have b' := back.1
    grind)
  have found := (ParitySenderScan.found _ _ (ParityExplore.dis v) hit).2.2
  exact ⟨_,stem,inner,found _ _ ⟨ro,ss,(p.units.parent _ _ sa pa).1⟩ tr,tg,tr⟩

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
    [DecidableEq F] [DecidableEq Q] in
theorem emptyArm (pr : c.parent p.g.block p.units.prev = some s)
    (pair : (s = x ∧ r = y) ∨ (s = y ∧ r = x)) :
    c.i = c.j ∧ ((c.xs = [] ∧ s = x ∧ r = y) ∨ (c.ys = [] ∧ s = y ∧ r = x)) := by
  have endMem {u v : Nat} {L : List Nat} (w : Way p.units u L v) :
      L = [] ∧ v = u ∨ v ∈ L := by
    induction w with
    | last => exact .inl ⟨rfl,rfl⟩
    | next _ _ _ ih =>
      rcases ih with ⟨_,rfl⟩|m
      · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ m)
  have no := (h.incoming pr).2.2
  have absent : s ∉ c.xs ++ c.ys.reverse := by
    intro m
    apply no
    have m' := List.mem_map_of_mem (f:=p.g.block) m
    unfold Cutout.keys
    dsimp only
    split
    · exact m'
    · exact List.mem_cons_of_mem _ m'
  have both : p.g.block s = p.g.block c.i ∧
      ((c.xs = [] ∧ s = x ∧ r = y) ∨ (c.ys = [] ∧ s = y ∧ r = x)) := by
    rcases pair with a|a
    · rcases endMem h.left with m|m
      · exact ⟨congrArg _ (a.1.trans m.2),.inl ⟨m.1,a⟩⟩
      · exact False.elim (absent (List.mem_append_left _ (a.1.symm ▸ m)))
    · rcases endMem h.right with m|m
      · exact ⟨(congrArg _ (a.1.trans m.2)).trans h.share.symm,.inr ⟨m.1,a⟩⟩
      · exact False.elim (absent (List.mem_append_right _ (List.mem_reverse.mpr (a.1.symm ▸ m))))
  refine ⟨?_,both.2⟩
  apply Classical.byContradiction
  intro ne
  apply no
  rw [Cutout.keys,ite_eq_right ne]
  exact List.mem_cons.mpr (.inl both.1)

def LeafEnds (p : Panel F Q) (c : Cutout) (x y : Nat) :=
  ∀ r s a, c.parent p.g.block p.units.prev = some s →
    ((s = x ∧ r = y) ∨ (s = y ∧ r = x)) →
    p.g.role a = .plus → p.g.block a ∉ c.keys p.g.block →
    p.units.prev (p.g.block a) ≠ some r

theorem parentEntries (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r)
    (no : ∀ s, Exception p c x y a r s → False) :
    let M := ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M
    let g := p.atlas.gate a
    M r g = p.M r g ∧ M g r = p.M g r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,e⟩ := h.exceptional v hit fresh sa outside pa bad
  exact no s e

theorem oldContact (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r)
    (no : ∀ s, Exception p c x y a r s → False) :
    Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M r (p.atlas.gate a) := by
  have ⟨l,m⟩ := h.parentEntries v hit fresh sa outside pa no
  unfold Touch
  rw [l,m]
  exact touched (oldGate sa pa).2.2

theorem keepContact (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (clean : LeafEnds p c x y)
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r) :
    Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M r (p.atlas.gate a) :=
  h.oldContact v hit fresh sa outside pa fun s e =>
    clean r s a e.pivot e.collision sa outside pa

theorem bothNonempty (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (left : c.xs ≠ []) (right : c.ys ≠ [])
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r) :
    Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M r (p.atlas.gate a) := by
  apply h.oldContact v hit fresh sa outside pa
  intro s e
  rcases (h.emptyArm e.pivot e.collision).2 with l|l
  · exact left l.1
  · exact right l.1

theorem distinctExits (v : Valid u p) (hit : meet p = some (x,y))
    (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (diff : c.i ≠ c.j)
    (sa : p.g.role a = .plus) (outside : p.g.block a ∉ c.keys p.g.block)
    (pa : p.units.prev (p.g.block a) = some r) :
    Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M r (p.atlas.gate a) :=
  h.oldContact v hit fresh sa outside pa (fun _ e => diff (h.emptyArm e.pivot e.collision).1)

#print axioms touched
#print axioms wired
#print axioms oldGate
#print axioms slackAt
#print axioms crosses
#print axioms newBud
#print axioms exceptional
#print axioms emptyArm
#print axioms parentEntries
#print axioms oldContact
#print axioms keepContact
#print axioms bothNonempty
#print axioms distinctExits
end Fork
end ForestLine.Executable
