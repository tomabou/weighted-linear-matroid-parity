import BoardCards
/-!
The new relation between split blocks suffices to verify full exterior
feasibility. Positive masks other than the paid parent must remain
inside individual child blocks on its old interior. This is a property
of the *old* membership directory, not a condition on the Schur table.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u level l : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def Intact (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat) (q : Tiles) :=
  ∀ l ∈ b.cs, l ≠ k → b.p.q l ≠ 0 →
    ∀ i ∈ b.w.panel, ∀ j ∈ b.w.panel, b.w.S l i = true → b.w.S l j = true →
    s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) →
    s.desk.s.g.block j = s.desk.s.g.block (bud b.w k) → q.key i = q.key j

structure Partial (a : Desk F P) (sc : Scalars P) : Prop where
  sparse : a.shelf.Sparse
  book : a.s.Catalogue sc
  links : a.s.Links a.shelf.M
  bound : a.unrestricted
  dual : Feasible a.s.g a.shelf.M
  active : a.marked
  idle : a.neutral

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Partial.live {d : Desk F P} (v : Partial d sc) (p : d.s.g.role i = .plus) :
    i ∈ d.shelf.axes := v.bound _ (v.book.candidate p)

theorem Partial.unique {d : Desk F P} (v : Partial d sc) : Unique d.s.g := by
  intro i j mi mj eq
  exact congrArg Subtype.val (ForestSidon.injective v.book.tree.model
    ((v.book.tree.data v.book.equation).singleAux (a:=⟨i,mi⟩) (b:=⟨j,mj⟩)
      (congrArg Lex.aux eq)))

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "U" => (s.spread b k m δ q p xs.length)
local notation "D" => (bud b.w k)

omit [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem status : (Z).desk.s.g.block i = if s.desk.s.g.block i = s.desk.s.g.block D
    then s.offset+q.key i else s.desk.s.g.block i := by
  rw [(table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.1]
  exact Log.splitKey

include a
omit [LT P] [Std.LawfulOrderLT P] in
theorem feasible (good : ParentReady b k) (geo : Intact s b k q) :
    Feasible (Z).desk.s.g (Z).desk.shelf.M := by
  intro i j off nz
  rw [matrix] at nz
  by_cases different : s.desk.s.g.block i ≠ s.desk.s.g.block j
  · rw [heights]
    exact a.exteriorPrice different (.inl nz)
  have same := Classical.byContradiction different
  unfold Outside at off
  rw [status,status,same] at off
  have center : s.desk.s.g.block j = s.desk.s.g.block D := by
    apply Classical.byContradiction
    intro no; rw [ite_eq_right no,ite_eq_right no] at off
    exact off rfl
  rw [ite_eq_left center,ite_eq_left center] at off
  obtain ⟨mi,mj⟩ := a.axisTouch (.inl nz)
  have valid := (retiredValid m a.valid good.coherent
    good.latch a.br.zero).1
  have cut := valid.dual i j nz
  have sub : ∀ l ∈ (retired b k m).cs, b.w.S l i = true → b.w.S l j = true → b.p.q l = 0 := by
    intro l ml ii ij
    obtain ⟨ne,old⟩ := b.nd.mem_erase_iff.mp ml
    apply Classical.byContradiction
    intro no
    exact off (congrArg (s.offset+·) (geo l old ne no i (insidePanel a.br.toExt mi)
      j (insidePanel a.br.toExt mj) ii ij (same.trans center) center))
  have disp := displays (xs:=xs) (q:=q) (pool:=pool) (p:=p) a
  rw [disp.height _ mi,disp.height _ mj]
  rw [separateZero (z:=(retired b k m).p.q) (w:=(retired b k m).w) sub] at cut
  unfold BoardHeight.h ParityProgressWitness.height
  grind only

include h lay
omit [LT P] [Std.LawfulOrderLT P] in
theorem partialState (good : ParentReady b k) (geo : Intact s b k q) (f : Faces q b.M pool)
    (roster : ∀ l ∈ q.units, (U).desk.Resting sc (pool l) (s.offset+l)) :
    Partial (Z).desk sc := by
  have sp : (Z).desk.shelf.Sparse := by
    rw [(table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
      (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
    exact a.sparse (e:=e) (p:=p)
  exact ⟨sp,h.catalogue a lay f roster,h.links a lay f,h.bounded a lay roster,
    feasible a good geo,h.marked a lay,h.neutral a lay⟩

#print axioms Partial.unique
#print axioms feasible
#print axioms partialState
end Thread
end BoardCalendar
