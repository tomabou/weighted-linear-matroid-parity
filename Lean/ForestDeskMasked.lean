import ForestDeskSides

/-!
# Exclusion of repeated direct collisions at a scheduled gate

If a gate is an actual donor, an occupied child cannot immediately
collide with its parent at the next positive shifted price. The proof
uses the computed clipped matrix (not a promise of a clearing sweep).
For a one-key fork, its sole old child must therefore have entered by
a non-donor. The donor condition is explicit: it is not inferred merely
from the existence of a normal old block.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProjection ParityClipGraft
  ParityUnits
variable {F P : Type} [Field F] [IntModule P]
  {a b : Desk F P} {i j r d x y : Nat} {c : Cutout}
  {δ : Lex P} {buds pts : List Nat}

omit [IntModule P] in
theorem outgoing {s : Book P} {M : Nat → Nat → F}
    (h : Front s.g pts M) (z : Touch M r d) :
    s.g.pos d ≠ s.g.pos r ∧ incoming M (create s.g d r i) ≠ 0 := by
  rcases z with z|z
  · obtain ⟨hr,hd,_⟩ := h _ _ z
    simp only [hr,hd,create,incoming,Bool.false_eq_true,↓reduceIte]
    exact ⟨by decide,z⟩
  obtain ⟨hd,hr,_⟩ := h _ _ z
  simp only [hr,hd,create,incoming,↓reduceIte]
  exact ⟨by decide,z⟩

omit [IntModule P] in
theorem aimed {s : Book P} {N : Nat → Nat → F} (h : Front s.g pts N)
    (od : s.g.pos d ≠ s.g.pos r) (hit : Touch N r i) :
    s.g.pos d = s.g.pos i ∧
    N (parent (create s.g d r i)).1 (parent (create s.g d r i)).2 ≠ 0 := by
  rcases hit with hit|hit
  · obtain ⟨hr,hi,_⟩ := h _ _ hit
    have hd : s.g.pos d = false := by grind only
    simp only [create,parent,hd,Bool.false_eq_true,↓reduceIte,hi]
    exact ⟨True.intro,hit⟩
  obtain ⟨hi,hr,_⟩ := h _ _ hit
  have hd : s.g.pos d = true := by grind only
  simp only [create,parent,hd,↓reduceIte,hi]
  exact ⟨True.intro,hit⟩

variable [LE P] [DecidableLE P] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P}

abbrev scheduled (a : Desk F P) (buds pts : List Nat) (δ : Lex P) :=
  ParityProgressStep.clip a.s.g a.shelf.M buds pts (δ+δ)

#print axioms outgoing
#print axioms aimed

namespace LiveState
variable (v : a.LiveState sc)
include v

theorem masked (front : Front a.s.g pts a.shelf.M)
    (all : ∀ i, a.s.g.role i = .plus → i ∈ pts)
    (unique : ∀ i ∈ buds, ∀ j ∈ buds, a.s.g.block i = a.s.g.block j → i = j)
    (positive : 0 < δ) (mi : a.s.g.role i = .plus)
    (pi : a.s.prev (a.s.g.block i) = some r)
    (donor : a.s.gate (a.s.g.block i) ∈ buds)
    (eq : (advance a.s.g δ).h r + (advance a.s.g δ).h i = 0) :
    ¬Touch (a.scheduled buds pts δ) r i := by
  intro hit
  let d := a.s.gate (a.s.g.block i)
  let f := create a.s.g d r i
  obtain ⟨sr,lt,no,ti⟩ := v.book.parent _ _ mi pi
  obtain ⟨pd,blk⟩ := v.book.entrance mi pi
  have down : a.s.g.role d = .minus := by
    have quiet := v.notIdle pd
    change a.s.g.role d ≠ .plus at no
    change a.s.g.role d ≠ .idle at quiet
    cases e : a.s.g.role d <;> grind only
  have off : Outside a.s.g r d := by
    intro e
    change a.s.g.block d = _ at blk
    rw [e,blk] at lt
    exact Nat.lt_irrefl _ lt
  obtain ⟨opp,nz⟩ := outgoing (s:=a.s) (i:=i) front (v.links _ _ mi pi)
  obtain ⟨aligned,aim⟩ := aimed (s:=a.s) (ParityClipGraft.clipped front buds (δ+δ)) opp hit
  simp only [advance,move,sr,mi] at eq
  have graft : Graft a.s.g a.shelf.M buds pts δ f :=
    ⟨donor,all _ mi,all _ sr,rfl,aligned,opp,blk,off,sr,mi,down,
      by change (a.s.g.h r - δ) + (a.s.g.h (a.s.gate (a.s.g.block i)) + δ) = 0; grind only,
      by change a.s.g.h i - δ = a.s.g.h (a.s.gate (a.s.g.block i)) + δ; grind only,nz⟩
  let idx := byList a.s.g buds pts
  obtain ⟨hf,hw,he⟩ := lookup_hits (covered v.injectivePrice buds pts unique) positive graft
    (A:=a.shelf.M) (fun _ _ _ _ => rfl)
  have tr := (admissible v.injectivePrice v.dual idx pts).1
  exact aim (trial_clear tr hf hw (δ+δ) (by rw [he]; exact Std.le_refl _))

theorem noUnary {u : Units b.s.g Nat}
    (front : Front a.s.g pts a.shelf.M)
    (all : ∀ i, a.s.g.role i = .plus → i ∈ pts)
    (unique : ∀ i ∈ buds, ∀ j ∈ buds, a.s.g.block i = a.s.g.block j → i = j)
    (positive : 0 < δ) (vb : b.LiveState sc)
    (after : b.s.g = advance a.s.g δ) (prev : u.prev = a.s.prev)
    (physical : b.shelf.M = a.scheduled buds pts δ)
    (hit : b.meet = some (x,y)) (f : Fork u x y c)
    (donor : a.s.gate (b.s.g.block c.neck) ∈ buds) :
    2 ≤ (c.keys b.s.g.block).length := by
  have pos := f.positive
  apply Classical.byContradiction
  intro short
  have one : (c.keys b.s.g.block).length = 1 := by omega
  obtain ⟨k,single⟩ := List.length_eq_one_iff.mp one
  have center (i : Nat) (m : b.s.g.block i ∈ c.keys b.s.g.block) :
      b.s.g.block i = b.s.g.block c.neck := by
    have n := f.root.2.1
    rw [single,List.mem_singleton] at m n
    exact m.trans n.symm
  obtain ⟨⟨diff,mx,my⟩,eq,touch⟩ := vb.found hit
  have allCases := f.outlets diff
  have root := f.root.2.2
  rw [physical] at touch
  rcases allCases with ⟨hx,hy⟩|⟨hx,pr⟩|⟨hy,pr⟩
  · exact diff ((center x hx).trans (center y hy).symm)
  · have px : a.s.prev (b.s.g.block x) = some y := by
      rw [←prev,center x hx,root,pr]
    rw [←center x hx,after] at donor
    rw [after] at px mx eq
    exact v.masked front all unique positive (i:=x) (r:=y) mx px donor
      (by rw [AddCommMonoid.add_comm]; exact eq) touch.symm
  have py : a.s.prev (b.s.g.block y) = some x := by
    rw [←prev,center y hy,root,pr]
  rw [←center y hy,after] at donor
  rw [after] at py my eq
  exact v.masked front all unique positive (i:=y) (r:=x) my py donor eq touch

#print axioms masked
#print axioms noUnary
end LiveState
end ForestLine.Executable.Desk
