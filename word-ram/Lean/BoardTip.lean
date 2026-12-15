import BoardRedirect
import ParityBR
/-!
The new contact for a retiring maximal block comes from the actual
tip edge in the old entry route, rather than an assumption that the
new endpoint has a particular height or that the Schur row survives.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape
  RebuildRetire RebuildBorder RebuildGraftDual
open ForestLine (Touch)
open RebuildMove (bud tip)
open ParityShieldPort (depth)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j l k x g : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P}

omit [Field F] in
theorem depthNull {w : World} {q : Nat → Lex P} {cs : List Nat}
    (off : ∀ l ∈ cs, w.S l i = true → q l = 0) : depth w.S q cs i = 0 := by
  induction cs with
  | nil => rfl
  | cons l cs ih =>
    rw [depth,ih (fun _ h => off _ (List.mem_cons_of_mem _ h))]
    split
    · rw [off _ List.mem_cons_self ‹_›]; grind
    grind

omit [Field F] in
theorem depthZero {w : World} {q : Nat → Lex P} {cs : List Nat}
    (off : ∀ l ∈ cs, w.S l i = false) : depth w.S q cs i = 0 := by
  induction cs with
  | nil => rfl
  | cons l cs ih =>
    rw [depth,off _ List.mem_cons_self,ih (fun _ h => off _ (List.mem_cons_of_mem _ h))]
    simp only [Bool.false_eq_true,↓reduceIte]; grind

theorem tipPrice (br : Border (retired b k m) b k)
    (top : ∀ l ∈ b.cs, b.w.S l (bud b.w k) = false)
    (inside : b.w.S k j = true)
    (eq : b.p.a (tip b.w k) + b.p.a j =
      sep b.w.S b.p.q b.cs (tip b.w k) j) :
    BoardHeight.h b j = BoardHeight.h b (bud b.w k) := by
  have off : ∀ l ∈ b.cs, l ≠ k → b.w.S l (tip b.w k) = false := by
    intro l hl ne
    have rest : l ∈ (retired b k m).cs := b.nd.mem_erase_iff.mpr ⟨ne,hl⟩
    have apart := br.apart _ rest
    change b.w.S l (b.w.t k).1 = b.w.S l (b.w.t k).2 at apart
    have old := top l hl
    unfold tip
    unfold bud at old
    split at old <;> split <;> grind only
  have depth0 : depth b.w.S b.p.q b.cs (tip b.w k) = 0 := by
    apply depthNull
    intro l hl x
    by_cases ne : l = k
    · subst l; exact br.zero
    rw [off l hl ne] at x
    contradiction
  have sub : ∀ l ∈ b.cs, b.w.S l (tip b.w k) = true → b.w.S l j = true := by
    intro l hl a
    by_cases ne : l = k
    · exact ne.symm ▸ inside
    exact False.elim (Bool.noConfusion (a.symm.trans (off _ hl ne)))
  rw [ParityShieldPort.diff sub,depth0] at eq
  have pair : b.p.a (tip b.w k) + b.p.a (bud b.w k) = 0 := by
    have p := br.pair
    change b.p.a (b.w.t k).1 + b.p.a (b.w.t k).2 = 0 at p
    unfold tip bud
    split <;> grind only
  unfold BoardHeight.h ParityProgressWitness.height
  rw [depthZero top]
  grind only

structure Face (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat) : Prop where
  top : ∀ l ∈ b.cs, b.w.S l (bud b.w k) = false
  block : ∀ i ∈ b.w.panel, b.w.S k i = true →
    s.desk.s.g.block i = s.desk.s.g.block (bud b.w k)
  single : ∀ i, s.desk.s.At (s.desk.s.g.block (bud b.w k)) i ↔ i = bud b.w k

def TipEdge (b : RebuildLive.State F (Lex P)) (k g j : Nat) :=
  j ∈ b.w.panel ∧ b.w.S k j = true ∧ j ≠ tip b.w k ∧ j ≠ g ∧
  Touch b.M (tip b.w k) j ∧ b.p.a (tip b.w k) + b.p.a j =
      sep b.w.S b.p.q b.cs (tip b.w k) j

omit [IntModule P] in
theorem survives (hk : k ∈ b.w.keys) (hj : j ∈ b.w.panel)
    (inside : b.w.S k j = true) (ne : j ≠ tip b.w k) :
    j ∈ (retired b k hk).w.panel := by
  have nb : j ≠ bud b.w k := by
    intro e
    rw [e,(RebuildMove.sides hk).2] at inside
    contradiction
  apply clean (RebuildRetire.ext hk) hj
  · change j ≠ (b.w.t k).1
    unfold bud at nb
    unfold tip at ne
    split at nb <;> split at ne <;> grind only
  change j ≠ (b.w.t k).2
  unfold bud at nb
  unfold tip at ne
  split at nb <;> split at ne <;> grind only

theorem matched {G : ParityBR.Graph Nat} {L : Nat → Prop} {z : Nat → Nat}
    (actual : ∀ i j, G.edge i j → Touch b.M i j ∧
       b.p.a i + b.p.a j = sep b.w.S b.p.q b.cs i j)
    (hit : ParityBR.Match G L z) (member : L (tip b.w k))
    (scope : ∀ j, L j → j ∈ b.w.panel ∧ b.w.S k j = true ∧ j ≠ g) :
    TipEdge b k g (z (tip b.w k)) := by
  obtain ⟨panel,inK,ne⟩ := scope _ (hit.maps _ member)
  exact ⟨panel,inK,(hit.non _ member).symm,ne,actual _ _ (hit.edge _ member)⟩

variable [LE P] {sc : Scalars P}

theorem Face.minus (h : Face s b k) (v : s.desk.LiveState sc)
    (ds : Displays (s.tick δ) b) (hk : k ∈ b.w.keys) (inside : b.w.S k j = true)
    (live : j ∈ b.w.panel) : s.desk.s.g.role j = .minus := by
  have ne : j ≠ bud b.w k := fun e => by
    rw [e,(RebuildMove.sides hk).2] at inside
    contradiction
  have block := h.block j live inside
  have np : s.desk.s.g.role j ≠ .plus := fun p => ne ((h.single _).mp ⟨p,block⟩)
  have ni : s.desk.s.g.role j ≠ .idle := fun p =>
    v.idle j (ds.axes.mem_iff.mpr live) p _ ((h.single _).mpr rfl).1 block.symm
  cases z : s.desk.s.g.role j <;> grind only

theorem Face.keepGate (h : Face s b k) (v : s.desk.LiveState sc)
    (ds : Displays (s.tick δ) b) (hk : k ∈ b.w.keys)
    (sx : s.desk.s.g.role x = .plus)
    (pa : s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k)) :
    s.desk.s.gate (s.desk.s.g.block x) ∈ (retired b k hk).w.panel := by
  let y := s.desk.s.gate (s.desk.s.g.block x)
  obtain ⟨member,blk,_⟩ := v.receives sx pa
  have live : y ∈ b.w.panel := ds.axes.mem_iff.mp member.1
  have ne : s.desk.s.g.block y ≠ s.desk.s.g.block (bud b.w k) := by
    rw [show s.desk.s.g.block y = s.desk.s.g.block x from blk]
    exact fun e => Nat.ne_of_gt (v.book.parent _ _ sx pa).2.1 (congrArg s.desk.s.depth e)
  have nt : y ≠ tip b.w k := fun e =>
    ne (h.block _ live (e.symm ▸ (RebuildMove.sides hk).1))
  have nb : y ≠ bud b.w k := fun e => ne (congrArg s.desk.s.g.block e)
  apply clean (RebuildRetire.ext hk) live
  · change y ≠ (b.w.t k).1
    unfold bud at nb
    unfold tip at nt
    split at nb <;> split at nt <;> grind only
  change y ≠ (b.w.t k).2
  unfold bud at nb
  unfold tip at nt
  split at nb <;> split at nt <;> grind only

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem TipEdge.redirect (edge : TipEdge b k g j)
    (h : Face s b k) (v : s.desk.LiveState sc) (pos : 0 < δ)
    (ds : Displays (s.tick δ) b) (br : Border (retired b k m) b k)
    (sx : s.desk.s.g.role x = .plus)
    (pa : s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k)) :
    let i := s.desk.s.gate (s.desk.s.g.block x)
    Touch (retired b k m).M j i ∧ BoardHeight.h (retired b k m) j +
      BoardHeight.h (retired b k m) i = 0 := by
  obtain ⟨live,inside,ne,_,hit,eq⟩ := edge
  have old : Touch s.desk.shelf.M (tip b.w k) j := by
    rw [← ds.matrix] at hit
    exact hit
  apply child v pos ds br sx pa (h.keepGate v ds m sx pa)
    (survives m live inside ne) old (h.minus v ds m inside live) (h.block _ live inside)
  have db := ds.axes.mem_iff.mp (v.live ((h.single _).mpr rfl).1)
  exact (ds.height j live).trans ((tipPrice br h.top inside eq).trans
    (ds.height _ db).symm)

#print axioms tipPrice
#print axioms survives
#print axioms matched
#print axioms Face.keepGate
#print axioms TipEdge.redirect
end BoardCalendar
