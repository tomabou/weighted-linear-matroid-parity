import BoardTraverse
/-!
Collapse the old-center directory into its constituent units on the
retired chart. Parent indices formerly attached to the deleted bud
are redirected to the last emitter. The depth stride leaves room for
every internal activation. Old exterior marks are not reset.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Log
def offset (s : Log F P) := Desk.spare (s.desk.shelf.axes.map s.desk.s.g.block)

def spread (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (q : Tiles) (p width : Nat) :=
  let old := s.tick δ
  let z := old.expand b k m (fun i => s.offset + q.key i) (fun i => s.offset + q.key (2*i))
  z.rebind {z.desk with s := {z.desk.s with
    prev := fun l => (old.desk.s.prev l).map (Book.reroute (bud b.w k) p)
    depth := fun l => old.desk.s.depth l * (width+1)}}

def openArm (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (q : Tiles) (pool : Nat → Roster) (r p : Nat)
    (xs : Legs) :=
  cascade q pool (s.spread b k m δ q p xs.length) r xs

def reopen [DecidableEq F] (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (q : Tiles) (pool : Nat → Roster) (g r : Nat) :=
  let z := orient b k r g (q.mate q.t) m
  s.openArm b k m δ q pool r z.2 (itinerary q b k g r m)

omit [Field F] [IntModule P] [LE P] in
theorem smallerBlock (x : Nat) (mi : i ∈ s.desk.shelf.axes) :
    s.desk.s.g.block i ≠ s.offset+x := by
  have e : s.desk.s.g.block i < s.offset := Desk.spareGt (List.mem_map_of_mem mi)
  omega

omit [LE P] in
theorem splitKey {width : Nat} :
    (s.spread b k m δ q p width).desk.s.g.block i =
      if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k)
      then s.offset + q.key i else s.desk.s.g.block i := rfl

omit [LE P] in
theorem splitRole {width : Nat} :
    (s.spread b k m δ q p width).desk.s.g.role i =
      if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k)
      then .idle else s.desk.s.g.role i := rfl
end Log

namespace Break
variable (a : Break s b k r g m sc δ) {width : Nat}
include a

theorem spreadHistory (co : Coherent b.w b.cs) (sealOK : Seal b k) :
    History sc (s.tick δ) (s.spread b k m δ q p width) := by
  obtain ⟨n,bn⟩ := a.oldNegative
  exact .thenDo (.drop m (fun i => s.offset + q.key i) (fun i => s.offset + q.key (2*i))
    a.chart.charted a.valid co sealOK a.br.zero a.part n bn)
    (.layout (List.Perm.refl _) (List.Perm.refl _) (fun _ _ => rfl) (fun _ _ => rfl))

theorem named (u : Inside q G b k g) :
    (s.spread b k m δ q p width).Named q s.offset := by
  intro i mi _
  obtain ⟨panel,inside⟩ := u.reach _ mi
  rw [Log.splitKey,ite_eq_left (a.neg.block _ panel inside)]

theorem vacant :
    (s.spread b k m δ q p width).Vacant q s.offset xs := by
  intro l _ i plus
  rw [Log.splitRole] at plus
  split at plus
  · contradiction
  next no =>
    rw [Log.splitKey,ite_eq_right no]
    exact Log.smallerBlock _ (a.old.live plus)

theorem rest {arc : Nat → Nat → Prop} (u : Inside q G b k g)
    (path : Route (Driven q pool) arc e p xs) :
    (s.spread b k m δ q p width).Rest xs := by
  intro i j mem
  have inside := u.reach i (Tiles.listed.mp
    (u.layout.pairFacts (path.member mem).1).1).1
  rw [Log.splitRole,ite_eq_left (a.neg.block _ inside.1 inside.2)]

theorem spreadUniform (old : s.Uniform) :
    (s.spread b k m δ q p width).Uniform := by
  let z := s.tick δ
  let f := fun i => s.offset + q.key i
  let o := fun i => s.offset + q.key (2*i)
  have pre : (z.expand b k m f o).Uniform := by
    apply old.tick.split a.chart.charted a.part
    intro i mi j mj eq
    change (s.spread b k m δ q p width).desk.s.g.block i =
      (s.spread b k m δ q p width).desk.s.g.block j at eq
    change s.desk.s.g.block i = s.desk.s.g.block j
    rw [Log.splitKey,Log.splitKey] at eq
    split at eq <;> split at eq
    · exact ‹s.desk.s.g.block i = _›.trans ‹s.desk.s.g.block j = _›.symm
    · exact False.elim (Log.smallerBlock _ (s:=s) (a.chart.axes.mem_iff.mpr mj) eq.symm)
    · exact False.elim (Log.smallerBlock _ (s:=s) (a.chart.axes.mem_iff.mpr mi) eq)
    · exact eq
  exact pre

omit a [Field F] [IntModule P] [LE P] in
theorem packedExit {z : Log F P} {level : Nat} {arc : Nat → Nat → Prop}
    (path : Route (Driven q pool) arc e p xs)
    (packed : z.Packed q pool r level xs) :
    z.desk.s.g.role p = .plus ∧ z.desk.s.depth (z.desk.s.g.block p) = level + xs.length := by
  induction path generalizing r level with
  | one _ =>
    have h := packed.1
    exact ⟨h.exit,by rw [←h.address];exact h.rank⟩
  | step v edge rest ih =>
    obtain ⟨p0,d0⟩ := ih packed.2
    exact ⟨p0,by rw [d0,List.length_cons]; omega⟩

#print axioms spreadHistory
#print axioms spreadUniform
#print axioms packedExit
end Break
end BoardCalendar
