import BoardSwing
/-!
A Book may price a hidden forward interior by the artificial minus
trajectory used by its search role. This is safe precisely because it is
not a candidate, belongs to a permanently forward region and has no
external contact. Every still reversible block, including ALL of its
interior, retains true prices. At phase boundaries the real dual is
reloaded; no proxy price is carried across a restart.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildLive RebuildBorderShape RebuildRetire RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} {s z w : Log F P} {a : Desk F P}
  {i j d t r x y k : Nat} {c : Cutout} {p : Roster}

def Seen (s : Log F P) (i : Nat) :=
  s.finalStage i = false ∨ s.desk.s.candidate i = true

def Dark (s : Log F P) (k : Nat) :=
  ∀ i ∈ s.desk.shelf.axes, s.desk.s.g.block i = k → s.finalStage i = false

def Covered (s : Log F P) :=
  ∀ i ∈ s.desk.shelf.axes, s.desk.s.g.role i = .idle → s.finalStage i = false

def Stable (s z : Log F P) :=
  ∀ i ∈ s.desk.shelf.axes, i ∈ z.desk.shelf.axes → z.Seen i → s.Seen i

theorem origin (a : Desk F P) : (init a).Covered := fun _ _ _ => rfl

theorem seenOfEntry {perm : Nat → Bool} (h : (s.enter a perm).Seen i)
    (link : a.s.candidate i = true → s.Seen i) : s.Seen i := by
  rcases h with h|h
  · exact .inl (Bool.or_eq_false_iff.mp h).1
  exact link h

theorem coveredWake (h : s.Covered) : (s.wake p x y).Covered := by
  intro i live idle
  change (if s.desk.s.g.block i = s.desk.s.g.block y then
    (if p.send y i then Role.plus else Role.minus) else s.desk.s.g.role i) = .idle at idle
  split at idle
  · split at idle <;> contradiction
  next ne =>
    have bit := h i live idle
    simp [wake,enter,bit,ne]

theorem stableWake (dormant : s.Dark (s.desk.s.g.block y)) :
    s.Stable (s.wake p x y) := by
  intro i live _ h
  apply seenOfEntry h
  intro m
  change (if s.desk.s.g.block i = s.desk.s.g.block y then
    decide (p.site i) else s.desk.s.candidate i) = true at m
  split at m
  next eq => exact .inl (dormant _ live eq)
  exact .inr m

theorem darkWake (dormant : s.Dark (s.desk.s.g.block y)) (rev : y ≠ p.stem) :
    (s.wake p x y).Dark (s.desk.s.g.block y) := by
  intro i live eq
  have before := dormant i live eq
  simp [wake,enter,before,rev]

theorem stablePaste {M K : Nat → Nat → F} : s.Stable (s.paste M K) := by
  intro i _ _ h
  exact seenOfEntry h (fun z => .inr z)

theorem Stable.trans (a : s.Stable z) (b : z.Stable w)
    (left : ∀ i, s.rank i ≤ z.rank i) (right : ∀ i, z.rank i ≤ w.rank i) :
    s.Stable w := by
  intro i m n h
  have live := middle left right m n
  exact a i m live (b i live n h)

variable [Field F] {b : RebuildLive.State F (Lex P)}
  {m : k ∈ b.w.keys} {key owner : Nat → Nat}

theorem stableSwing : s.Stable (s.swing d r) := by
  intro i _ _ h
  exact seenOfEntry h (fun z => .inr z)

theorem coveredSwing (h : s.Covered) : (s.swing d r).Covered := by
  intro i live idle
  change (if s.desk.s.g.block i = s.desk.s.g.block d then
    (if s.desk.s.candidate i = true ∧ i ≠ d then Role.plus else Role.minus)
    else s.desk.s.g.role i) = .idle at idle
  split at idle
  · split at idle <;> contradiction
  next ne =>
    have bit := h i live idle
    simp [swing,enter,ne,bit]

theorem stableScrub : s.Stable (s.scrub d r) := fun _ _ _ h => h

variable [IntModule P] {δ : Lex P}

omit [Field F] in
theorem stableTick : s.Stable (s.tick δ) := fun _ _ _ h => h

omit [IntModule P] in
theorem stableDrop : s.Stable (s.expand b k m key owner) := by
  intro i _ _ h
  apply seenOfEntry h
  intro v
  change (if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) then false
    else s.desk.s.candidate i) = true at v
  split at v
  · contradiction
  exact .inr v

omit [IntModule P] in
theorem coveredDrop (cov : s.Covered) (ds : Charted s b)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N))
    (neg : s.Dark (s.desk.s.g.block (bud b.w k))) :
    (s.expand b k m key owner).Covered := by
  intro i live idle
  have perm : (s.expand b k m key owner).desk.shelf.axes.Perm (retired b k m).w.panel :=
    RebuildRep.concat (s:=retired b k m) part
  have old := ds.axes.mem_iff.mpr (insidePanel (RebuildRetire.ext m) (perm.mem_iff.mp live))
  change (if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) then Role.idle
    else s.desk.s.g.role i) = .idle at idle
  have bit : s.finalStage i = false := by
    split at idle
    next eq => exact neg _ old eq
    exact cov _ old idle
  simp [expand,enter,bit]

def Mirror (s : Log F P) (b : RebuildLive.State F (Lex P)) :=
  ∀ i ∈ b.w.panel, s.Seen i → s.desk.s.g.h i = BoardHeight.h b i

def refresh (a : Desk F P) (b : RebuildLive.State F (Lex P)) :=
  init {a with s := {a.s with g := {a.s.g with h := BoardHeight.h b}}}

omit [Field F] in
theorem restart : (refresh a b).Mirror b ∧ (refresh a b).Covered :=
  ⟨fun _ _ _ => rfl,origin _⟩

theorem Mirror.drop (same : s.Mirror b) (ds : Charted s b)
    (br : Border (retired b k m) b k)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)) :
    (s.expand b k m key owner).Mirror (retired b k m) := by
  intro i live seen
  have perm : (s.expand b k m key owner).desk.shelf.axes.Perm (retired b k m).w.panel :=
    RebuildRep.concat (s:=retired b k m) part
  have old := insidePanel br.toExt live
  exact (same i old (stableDrop _ (ds.axes.mem_iff.mpr old)
    (perm.mem_iff.mpr live) seen)).trans (BoardHeight.extend br live)

variable [LE P]

theorem stableFold (plan : s.desk.s.Plan c t d)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d)) : s.Stable (s.fold c t d) := by
  intro i live _ h
  apply seenOfEntry h
  intro m
  have off : i ≠ d := fun e => fresh.2.1 (e ▸ live)
  exact .inr (((plan.named off).mp m).elim (fun j => j.1) (fun j => j.1))

theorem coveredFold (cov : s.Covered) : (s.fold c t d).Covered := by
  intro i live idle
  change (if i = t ∨ i = d then Role.minus else
    if s.desk.s.activeKey c (s.desk.s.g.block i) then
      if s.desk.s.keep c i then Role.plus else Role.minus
    else s.desk.s.g.role i) = .idle at idle
  split at idle
  · contradiction
  next ne =>
    split at idle
    · split at idle <;> contradiction
    next off =>
      have before := (Shelf.axisRead (s:=s.desk.shelf) (d:=s.desk.tag c t d)).mp live
      have old : i ∈ s.desk.shelf.axes := before.resolve_right (fun q => ne q.2)
      have bit := cov i old idle
      simp [fold,enter,bit,off,not_or.mp ne]

#print axioms stableWake
#print axioms stableSwing
#print axioms stableFold
#print axioms Stable.trans
#print axioms coveredFold
#print axioms coveredDrop
#print axioms Mirror.drop
#print axioms restart
end BoardCalendar.Log
