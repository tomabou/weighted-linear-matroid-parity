import ParityClipRay
import ParityTerminationWatch
import ParityHunt
import ParityInvariantCarry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! A controller made of two bounded searches. The obligations here are
single local transformations, reassembly of the forest from a normalized
exchange, and a transition record for consecutive closed searches. -/
namespace ParityNavigate
open Lean.Grind ParityGuard ParitySenderTrack ParitySenderScan ParityBud ParityLayout
  ParityBridge ParityPad ParityCollision ParityCode ParityExplore ParityDefect
  ParityDial ParityFrontier ParityUnperturb ParityLoop ParitySenderCuts ParityHunt
variable {F P Q S T : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {d : Engine F Q S T} {sc : Scalars P} {π : Forget Q P}
  {J : T → Prop} {I : S → Prop} {s : Scalars Q}
abbrev Census := ParityTermination.Snapshot Nat Nat

def next (u : Input F P) (d : Engine F Q S T) (t : T) (x : Q) :=
  settle u d (d.refresh t x (nextMatrix (d.view t) (d.schedule t) x))

def rank (d : Engine F Q S T) (m : T → Census) (t : T) :=
  if (meet (d.view t)).isSome then 0 else (m t).fuel + 1

def Ready (u : Input F P) (d : Engine F Q S T) (J : T → Prop) (t : T) :=
  J t ∧ Basis (matrix u) u.rows (d.view t).B ∧ 0 < defect (d.view t).B (lines u)

def Idle (d : Engine F Q S T) (t : T) :=
  meet (d.view t) = none ∧ discover (d.view t) = none

/-- The exchange uses the discovered endpoints and the same path. A
partition into retiring and retained dummy coordinates is chosen only
after the discovery. Cuts are allowed to reserve new off-axis labels. -/
structure Linked (p : Panel F Q) (i j : Nat) {B' : List Nat}
    (z : Collision u p.B B' Q) : Prop where
  x : z.x = i
  y : z.y = j
  path : ParitySenderPair.path z.atlas z.x z.y = ParitySenderPair.path p.atlas i j
  rest : z.N = p.N
  rows : (z.D++z.U).Perm (p.D++p.U)
  cols : (z.E++z.W).Perm (p.E++p.W)
  matrix : z.M = p.M
  inverse : z.K = p.K
  heights : z.dual.h = p.dual.h
  prices : z.dual.q = p.dual.q
  cuts : z.dual.cs = p.dual.cs
  members : ∀ k ∈ p.dual.cs, ∀ x ∈ axis p, z.dual.S k x = p.dual.S k x

omit [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [IntModule P] [LE P] [DecidableLE P] in
theorem linkedExchange {p : Panel F Q} {i j : Nat} {B' : List Nat} (v : Valid u p)
    (f : meet p = some (i,j)) (diff : root p.units i ≠ root p.units j)
    (l : Transfer p i j B') : Linked p i j (exchange v f diff l) :=
  ⟨rfl,rfl,rfl,rfl,.refl _,.refl _,rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

structure Local (u : Input F P) (sc : Scalars P) (π : Forget Q P)
    (d : Engine F Q S T) (I : S → Prop) (J : T → Prop) where
  even : u.m % 2 = 0
  rules : Rules u d J
  load : ∀ a, I a → Basis (matrix u) u.rows (d.read a) → 0 < defect (d.read a) (lines u) →
    J (d.start a) ∧ (d.view (d.start a)).B = d.read a
  census : T → Census
  shape : ∀ t, Ready u d J t → Idle d t → ParityTerminationForest.Shape (census t) (lines u)
  vert : T → Nat → Role
  cut : T → Nat → Role
  signs : ∀ t, Ready u d J t → Idle d t →
    ParityClipRay.Signs u (d.view t) (d.schedule t) (vert t) (cut t)
  renew : ∀ t (h : Ready u d J t) (e : Idle d t) x, Fired (ParityClipRay.setup (rules.valid t h.1) (signs t h e)) x →
    let t' := d.refresh t x (nextMatrix (d.view t) (d.schedule t) x)
    J t' ∧ (d.view t').B = (d.view t).B
  edits : ∀ t (h : Ready u d J t) (e : Idle d t) x, Fired (ParityClipRay.setup (rules.valid t h.1) (signs t h e)) x →
    let t' := next u d t x
    ∀ (h' : Ready u d J t') (e' : Idle d t'),
      ParityTerminationWatch.Between (ParityClipRay.setup (rules.valid t h.1) (signs t h e)) (ParityClipRay.setup (rules.valid t' h'.1) (signs t' h' e')) x
        (census t) (census t')
  slots : ∀ t, Ready u d J t → ∀ i j, meet (d.view t) = some (i,j) →
    root (d.view t).units i ≠ root (d.view t).units j →
    let a := d.augment t i j
    ∃ z : Collision u (d.view t).B (d.read a) Q,
      Linked (d.view t) i j z ∧ ParityInvariant.Trace u sc π z ∧
        (ParityInvariantCarry.Follow u sc π z → 0 < defect (d.read a) (lines u) → I a)

def Pass (u : Input F P) (sc : Scalars P) (π : Forget Q P)
    (d : Engine F Q S T) (I : S → Prop) (B : List Nat) (o : Option S) :=
  ∃ a, o = some a ∧ ∃ z : Collision u B (d.read a) Q,
    (defect B (lines u) = 2 → Last u sc π z) ∧
    (After z → (Guarded z → Carried z) → 0 < defect (d.read a) (lines u) → I a)

variable (c : Local u sc π d I J) (s)
include c

theorem seek (k : Nat) (t : T) (h : Ready u d J t) (done : Done (d.view t))
    (room : rank d c.census t < k) :
    Pass u sc π d I (d.view t).B (run u d s k t) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [ParityHunt.run]
    dsimp only
    rcases done with ⟨i,j,f,diff⟩|e
    · rw [f]
      obtain ⟨_,_,tr,back⟩ := c.slots _ h _ _ f diff
      exact ⟨_,rfl,ParityInvariantCarry.advance tr h.2.1 back⟩
    · rw [e.1]
      dsimp only
      obtain ⟨x,evalX,fire⟩ := actual s c.even (c.rules.valid t h.1)
        h.2.1 h.2.2 e.1 e.2 (ParityClipRay.setup (c.rules.valid t h.1) (c.signs t h e))
      rw [evalX,Option.bind_some]
      obtain ⟨j,b⟩ := c.renew t h e x fire
      obtain ⟨j',b',stop⟩ := settled c.rules j
      have eq : (d.view (next u d t x)).B = (d.view t).B := b'.trans b
      have fresh : Ready u d J (next u d t x) := ⟨j',by rw [eq]; exact h.2⟩
      have dec : rank d c.census (next u d t x) < rank d c.census t := by
        unfold rank
        rw [e.1]
        rcases (show Done (d.view (next u d t x)) from stop) with ⟨i,j,f,_⟩|blank
        · simp [f]
        obtain ⟨y,_,fired⟩ := actual s c.even (c.rules.valid _ fresh.1) fresh.2.1
          fresh.2.2 blank.1 blank.2 (ParityClipRay.setup (c.rules.valid _ fresh.1) (c.signs _ fresh blank))
        have z := decreases fire (ParityTerminationWatch.step fire fired (c.edits t h e x fire fresh blank))
        simpa only [blank.1,Option.isSome_none,Bool.false_eq_true,ite_false,
          Nat.add_lt_add_iff_right] using z
      rw [←eq]
      exact ih _ fresh stop (by omega)

theorem controller : Controller u sc π d.read (tick u d s) I := by
  constructor
  intro a hi base pos
  obtain ⟨ok,b⟩ := c.load a hi base pos
  obtain ⟨j,b',done⟩ := settled c.rules ok
  let z := settle u d (d.start a)
  have eq : (d.view z).B = d.read a := b'.trans b
  have r : Ready u d J z := ⟨j,by rw [eq]; exact ⟨base,pos⟩⟩
  have room : rank d c.census z < 9 * (lines u).length + 2 := by
    unfold rank
    rcases (show Done (d.view z) from done) with ⟨i,l,f,_⟩|blank
    · simp [f]
    have := ParityTerminationForest.linear (c.shape z r blank)
    rw [blank.1]
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    omega
  have good := seek s c _ z r done room
  rw [eq] at good
  exact good

#print axioms linkedExchange
#print axioms seek
#print axioms controller
end ParityNavigate
