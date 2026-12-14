import BoardDelete
import BoardSample
/-!
Within a phase a sample is followed by an accepted time and a finite
sequence of zero-clock edits. The inductive relation below contains
only those concrete edits, not pairwise scan constraints. Matrix edits
can even be arbitrary; no support monotonicity enters the argument.
Turning a negative unit forward uses its geometric orientation bit.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildMove RebuildLive RebuildBorderShape RebuildRep
  RebuildSupport RebuildRetire RebuildPrices RebuildBorder RebuildGraftDual
  RebuildDropDual FiveScanOuter
variable {F P : Type} [Field F] [IntModule P] [LE P] (sc : Scalars P)

/-- A change to ordering, parent addresses or matrix representation.
Only heights and roles on current labels affect the age argument. -/
def Log.rebind (s : Log F P) (a : Desk F P) := {s with desk := a}

omit [Field F] [IntModule P] [LE P] in
theorem Log.rebindFlat {s : Log F P} {a : Desk F P}
    (axes : a.shelf.axes.Perm s.desk.shelf.axes)
    (roles : ∀ i ∈ a.shelf.axes, a.s.g.role i = s.desk.s.g.role i)
    (prices : ∀ i ∈ a.shelf.axes, a.s.g.h i = s.desk.s.g.h i) : s.flat (s.rebind a) := by
  refine ⟨?_,fun i _ h => prices i h⟩
  intro i
  apply Nat.le_of_eq
  by_cases live : i ∈ a.shelf.axes
  · simp [rank,rebind,live,axes.mem_iff.mp live,roles i live] <;> rfl
  simp [rank,rebind,live,mt axes.mem_iff.mpr live] <;> rfl

inductive History : Log F P → Log F P → Prop where
  | same (s : Log F P) : History s s
  | thenDo {s q r} : History s q → History q r → History s r
  | layout {s : Log F P} {a : Desk F P}
      (rows : a.shelf.rows.Perm s.desk.shelf.rows)
      (cols : a.shelf.cols.Perm s.desk.shelf.cols)
      (roles : ∀ i ∈ a.shelf.axes, a.s.g.role i = s.desk.s.g.role i)
      (prices : ∀ i ∈ a.shelf.axes, a.s.g.h i = s.desk.s.g.h i) :
      History s (s.rebind a)
  | matrix (s : Log F P) (M K : Nat → Nat → F) : History s (s.paste M K)
  | wake {s : Log F P} (p : Roster) {x y : Nat} (v : s.desk.LiveState sc)
      (e : s.desk.Discovery x y) : History s (s.wake p x y)
  | reattach {s : Log F P} (p : Roster) (x y : Nat)
      (vacant : ∀ i, s.desk.s.g.role i = .plus →
        s.desk.s.g.block i ≠ s.desk.s.g.block y) : History s (s.wake p x y)
  | contract {s : Log F P} {c : Cutout} {t d : Nat} (v : s.desk.s.Catalogue sc)
      (a : s.desk.s.Plan c t d) (fresh : s.desk.shelf.Fresh (s.desk.tag c t d))
      (nt : s.used t = false) (nd : s.used d = false) : History s (s.fold c t d)
  | fold {s : Log F P} {c : Cutout} {t d : Nat} (v : s.desk.LiveState sc)
      (a : s.desk.s.Plan c t d) (fresh : s.desk.shelf.Fresh (s.desk.tag c t d))
      (nt : s.used t = false) (nd : s.used d = false) : History s (s.fold c t d)
  | turn {s : Log F P} (p : Roster) (x : Nat)
      (n : ForestChain.Node Nat s.desk.s.ls (s.desk.s.Own (s.desk.s.g.block p.stem)))
      (back : s.desk.s.Backward sc (s.desk.s.g.block p.stem) p.stem n)
      (reversed : s.finalStage p.stem = false) : History s (s.turn p x)
  | drop {s : Log F P} {b : RebuildLive.State F (Lex P)}
      {k : Nat} (m : k ∈ b.w.keys) (key owner : Nat → Nat)
      (ds : Charted s b) (v : RebuildPrices.Feasible b.w b.cs b.M b.p)
      (coherent : Coherent b.w b.cs) (latch : Seal b k) (zero : b.p.q k = 0)
      (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N))
      (n : ForestChain.Node Nat s.desk.s.ls (s.desk.s.Own (s.desk.s.g.block (bud b.w k))))
      (back : s.desk.s.Backward sc (s.desk.s.g.block (bud b.w k)) (bud b.w k) n) :
      History s (s.expand b k m key owner)

variable {sc} {s q : Log F P}

theorem History.flat (h : History sc s q) : s.flat q := by
  induction h with
  | same s => exact .refl s
  | thenDo _ _ l r => exact l.trans r
  | layout u v r p => exact Log.rebindFlat (u.append v) r p
  | matrix s M K => exact Log.matrix M K
  | wake p v e => exact Log.discovery v e
  | reattach p x y empty =>
    apply Log.Legal.flatStep
    refine ⟨fun _ a n => False.elim (n a),?_,fun _ _ _ => rfl⟩
    exact fun i _ _ si => .inl ((Desk.Discovery.off (p:=p) (x:=x) (empty i si)).1.trans si)
  | @contract s c t d v a fresh nt nd =>
    apply Log.Legal.flatStep
    constructor
    · intro i m no
      have q := (Shelf.axisRead (s:=s.desk.shelf) (d:=s.desk.tag c t d)).mp m
      rcases (q.resolve_left no).2 with l|r
      · change i = t at l; exact l.symm ▸ nt
      change i = d at r; exact r.symm ▸ nd
    · exact fun _ _ _ si => .inl (a.retained v si)
    intro i m _
    exact (Book.oldAxis fresh m).1
  | fold v a fresh nt nd => exact Log.fused v a fresh nt nd
  | turn p x n back rev => exact Log.exposed n back rev
  | drop m key owner ds v co latch zero part n back =>
    exact (Log.shadow (key:=key) (owner:=owner) ds
      (RebuildRetire.border m v co latch zero) part (fun i => (back.names i).mp)).1

namespace Sample
variable [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
  {xs : List (Sample F P)} {W : Nat}

/-- The cap must be the actual positive cap (or absent); the caller is
responsible for its identification with the geometric cap. -/
def Next (sc : Scalars P) (a b : Sample F P) :=
  (∀ t, a.cap = some t → 0 < t) ∧
  ∃ δ, a.timed sc = some δ ∧ History sc (a.s.tick δ) b.s

theorem chain (h : Chain (Next sc) xs) : Chain (Join sc) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys =>
      obtain ⟨⟨ok,δ,m,hist⟩,rest⟩ := h
      exact ⟨⟨ok,δ,m,hist.flat⟩,ih rest⟩

theorem track (axis : Within W xs) (h : Chain (Next sc) xs) :
    (xs.map shot).Pairwise (fun a b => FiveScanCost.Rel (entry a) (entry b)) ∧
    FiveScanCost.Trace (List.range W) 2 ((xs.map shot).map Snapshot.task) ∧
    FiveScanCost.total ((xs.map shot).map Snapshot.task) ≤ 2*W*W + xs.length :=
  ⟨relation (chain h),priced axis (chain h)⟩

#print axioms History.flat
#print axioms chain
#print axioms track
end Sample
end BoardCalendar
