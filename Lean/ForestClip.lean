import ForestShelfSupport

/-!
If a common-root collision leads to a normal contraction, the new
pivot is certified by the actual parent contact read from the old
atlas. This covers a two-outlet normal center as well. A direct
parent collision is erased in both field orientations.
-/
namespace ForestLine.Executable
open Lean.Grind ParityGuard ParityCode ParityExplore ParitySenderTrack ParityGrowthFork
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {p : Panel F Q} {u : Input F P} {x y i r t b : Nat} {c : Cutout}

def Cutout.atPanel (c : Cutout) (p : Panel F Q) (t b : Nat) :=
  c.clip p.g.block p.units.prev p.atlas.gate t b

namespace Fork
variable (h : Fork p.units x y c)
include h

theorem neck {r : Nat} (e : c.parent p.g.block p.units.prev = some r) :
    let g := p.atlas.gate c.neck
    p.g.block g ∈ c.keys p.g.block ∧ Outside p.g r g ∧ p.graph.edge r g := by
  obtain ⟨s,m,pr⟩ := h.root
  obtain ⟨live,a,at'⟩ := p.atlas.input _ _ s (pr.trans e)
  have g := (at' _ live).1
  have ink := g.symm ▸ m
  exact ⟨ink,fun eq => (h.incoming e).2.2 (eq.symm ▸ ink),a⟩

theorem erases (v : Valid u p) (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (e : c.parent p.g.block p.units.prev = some r)
    (mi : i ∈ ParityExplore.axis p) (inc : p.g.block i ∈ c.keys p.g.block) :
    ¬Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M r i := by
  have edge := ((p.dual.edge _ _).mp (h.neck e).2.2).1
  have out : (c.atPanel p t b).inside r = false := by
    have no := (h.incoming e).2.2
    simp [Cutout.atPanel,Cutout.clip,no]
  exact Shelf.vanish (Shelf.valid v).2 fresh e edge out (Shelf.atBud ..)
    ((Shelf.inside fresh mi).mpr inc)

theorem direct (link : p.units.prev (p.g.block x) = some y ∨
    p.units.prev (p.g.block y) = some x) :
    (c.parent p.g.block p.units.prev = some y ∧ p.g.block x ∈ c.keys p.g.block) ∨
    (c.parent p.g.block p.units.prev = some x ∧ p.g.block y ∈ c.keys p.g.block) := by
  have d := h.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at d
  rcases link with l|r
  · obtain ⟨eq,a,b⟩ := together h.left h.right h.share
      (fun _ i j => d.2.2 _ i _ (List.mem_reverse.mpr j) rfl) l
    have yj : y = c.j := by
      have k := h.right
      rw [b] at k
      cases k; rfl
    exact .inl (by simp [Cutout.keys,Cutout.parent,eq,a,b,yj])
  obtain ⟨eq,a,b⟩ := together h.right h.left h.share.symm
    (fun _ i j => d.2.2 _ j _ (List.mem_reverse.mpr i) rfl) r
  have xi : x = c.i := by
    have k := h.left
    rw [b] at k
    cases k; rfl
  exact .inr (by simp [Cutout.keys,Cutout.parent,eq,a,b,xi])

theorem immediate (v : Valid u p) (fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b))
    (edge : p.graph.edge x y) (single : (c.keys p.g.block).length = 1) :
    ¬Touch ((Shelf.fromPanel p).applyClip (c.atPanel p t b)).M x y := by
  have hit := (p.dual.edge _ _).mp edge
  have real : x ∈ ParityExplore.axis p ∧ y ∈ ParityExplore.axis p := by
    rcases hit.1 with ⟨a,b,_⟩|⟨a,b,_⟩
    · exact ⟨List.mem_append_left _ a,List.mem_append_right _ b⟩
    exact ⟨List.mem_append_right _ b,List.mem_append_left _ a⟩
  rcases h.direct (h.adjacent.mpr single) with ⟨e,m⟩|⟨e,m⟩
  · exact fun z => h.erases v fresh e real.1 m z.symm
  exact h.erases v fresh e real.2 m

#print axioms neck
#print axioms erases
#print axioms direct
#print axioms immediate

end Fork
end ForestLine.Executable
