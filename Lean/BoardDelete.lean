import BoardEdits
import BoardHeight
/-!
A zero-price negative gate is removed by the actual masked Schur
operation.  Its old single sender (the bud) is retired, not left as a
reusable inert coordinate.  The geometric block/owner directory on the
newly opened interior can be arbitrary for this cost theorem: we use
no assertion that an interior pair stays coalesced, no assumption on
later receiver signs, and no invariance of matrix support.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable RebuildGeometry
  RebuildMove RebuildLive RebuildBorderShape RebuildRep RebuildSupport RebuildRetire
  RebuildPrices RebuildBorder RebuildGraftDual RebuildDropDual
variable {F P X : Type} [Field F] [IntModule P]
  {s : Log F P} {b : RebuildLive.State F (Lex P)} {k i : Nat} {A : X → Nat → F} {rows : List X}

structure Charted (s : Log F P) (b : RebuildLive.State F (Lex P)) : Prop where
  axes : s.desk.shelf.axes.Perm b.w.panel
  matrix : s.desk.shelf.M = b.M
  dummies : s.desk.shelf.D.Perm (D b.w)
  extras : s.desk.shelf.E.Perm (E b.w)

structure Displays (s : Log F P) (b : RebuildLive.State F (Lex P)) : Prop where
  axes : s.desk.shelf.axes.Perm b.w.panel
  matrix : s.desk.shelf.M = b.M
  height : ∀ i ∈ b.w.panel, s.desk.s.g.h i = BoardHeight.h b i
  dummies : s.desk.shelf.D.Perm (D b.w)
  extras : s.desk.shelf.E.Perm (E b.w)

omit [Field F] in
theorem Displays.charted (ds : Displays s b) : Charted s b :=
  ⟨ds.axes,ds.matrix,ds.dummies,ds.extras⟩

namespace Log

def expand (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat) (m : k ∈ b.w.keys)
    (key owner : Nat → Nat) : Log F P :=
  let q := retired b k m
  let w := s.desk.s
  let center := w.g.block (bud b.w k)
  let old := s.desk.shelf
  let out : Shelf F := ⟨old.B,old.N,D q.w,E q.w,q.M,old.K⟩
  let book : Book P := {w with
    g := {w.g with
      block := fun i => if w.g.block i = center then key i else w.g.block i
      h := w.g.h
      role := fun i => if w.g.block i = center then .idle else w.g.role i}
    candidate := fun i => if w.g.block i = center then false else w.candidate i
    owner := fun i => if w.owner i = center then owner i else w.owner i}
  s.enter ⟨out,book⟩ (fun _ => false)

variable {m : k ∈ b.w.keys} {key owner : Nat → Nat}

theorem shadow (ds : Charted s b) (zero : Border (retired b k m) b k)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N))
    (single : ∀ i, s.desk.s.At (s.desk.s.g.block (bud b.w k)) i → i = bud b.w k) :
    let q := s.expand b k m key owner
    s.flat q ∧ Charted q (retired b k m) := by
  have eq : (s.expand b k m key owner).desk.shelf.axes.Perm (retired b k m).w.panel :=
    RebuildRep.concat (s:=retired b k m) part
  refine ⟨Legal.flatStep ?_,eq,rfl,List.Perm.refl _,List.Perm.refl _⟩
  constructor
  · intro i n no
    exact False.elim (no (ds.axes.mem_iff.mpr (insidePanel zero.toExt (eq.mem_iff.mp n))))
  · intro i _ n plus
    have away : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k) := by
      intro same
      have inside := eq.mem_iff.mp n
      have outside := oldAway zero.toExt inside
      have hit := single i ⟨plus,same⟩
      rcases budSlot b.w k with l|r
      · exact outside.1 (hit.trans l)
      exact outside.2 (hit.trans r)
    left
    change (if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) then Role.idle
      else s.desk.s.g.role i) = .plus
    rw [ite_eq_right away,plus]
  exact fun _ _ _ => rfl

theorem expanded (ds : Displays s b) (zero : Border (retired b k m) b k)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N))
    (single : ∀ i, s.desk.s.At (s.desk.s.g.block (bud b.w k)) i → i = bud b.w k) :
    let q := s.expand b k m key owner
    s.flat q ∧ Displays q (retired b k m) := by
  obtain ⟨simple,chart⟩ := shadow (key:=key) (owner:=owner) ds.charted zero part single
  refine ⟨simple,chart.axes,rfl,?_,List.Perm.refl _,List.Perm.refl _⟩
  intro i m
  exact (ds.height i (insidePanel zero.toExt m)).trans (BoardHeight.extend zero m)

variable [LE P] {sc : Scalars P}

theorem linked (ds : Displays s b) (v : RebuildPrices.Feasible b.w b.cs b.M b.p)
    (coherent : Coherent b.w b.cs) (latch : Seal b k) (zero : b.p.q k = 0)
    (bt : BT1 b A rows s.desk.shelf.B s.desk.shelf.N s.desk.shelf.K)
    (ax : Axis b s.desk.shelf.B s.desk.shelf.N)
    {n : ForestChain.Node Nat s.desk.s.ls (s.desk.s.Own (s.desk.s.g.block (bud b.w k)))}
    (negative : s.desk.s.Backward sc (s.desk.s.g.block (bud b.w k)) (bud b.w k) n) :
    let q := s.expand b k m key owner
    let b' := retired b k m
    s.flat q ∧ Displays q b' ∧ BT1 b' A rows q.desk.shelf.B q.desk.shelf.N q.desk.shelf.K ∧
      Axis b' q.desk.shelf.B q.desk.shelf.N ∧ q.desk.shelf.Sparse := by
  have br := RebuildRetire.border m v coherent latch zero
  obtain ⟨flat,display⟩ := expanded (key:=key) (owner:=owner) ds br bt.1
    (fun i => (negative.names i).mp)
  have box := dropAxis ax m
  exact ⟨flat,display,dropRep br bt,box,display.axes.nodup_iff.mpr (retired b k m).w.labels,box⟩

#print axioms shadow
#print axioms expanded
#print axioms linked
end Log
end BoardCalendar
