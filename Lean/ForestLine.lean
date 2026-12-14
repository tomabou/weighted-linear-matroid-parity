import ForestMerge
import ForestPlain
import ParityGrowthFork

/-!
Instantiate the two-directional segment construction on the actual
parent paths produced by ParityGrowthSolve; neither the tag equations
nor the branch supports are part of the assumptions.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGrowth
  ParityGrowthSolve ParityGrowthFork ParityGrowthLift ParitySenderTrack
  ParityPricePlain ForestChain
variable {F P : Type} {u : Input F P}

def coeff (B : List Nat) (k : Nat) := 2 * sign B (2*k)

theorem oneGood {B : List Nat} {k : Nat} (hk : k ∈ ids u) :
    Good (ids u) (coeff B) (fun i => i = k) (digit k (coeff B k)) := by
  refine ⟨⟨k,?_⟩,?_,?_⟩
  · simp only [digit,coeff,sign,ite_true]; split <;> decide
  · intro i ne
    have e : i = k := Classical.byContradiction (fun h => ne (ite_eq_right h))
    subst i
    exact ⟨rfl,hk,ite_eq_left rfl⟩
  intro i
  simp only [digit,coeff,sign]
  split <;> first | decide | (split <;> decide)

def single (B : List Nat) (x : Nat) (mem : x/2 ∈ ids u) :
    Node Nat (ids u) (fun i => i = x/2) where
  live y := y = x
  tag _ := digit (x/2) (coeff B (x/2))
  good := fun _ _ => (oneGood (B := B) mem).foot
  sep := fun _ _ hx hy _ => hx.trans hy.symm

def line (B : List Nat) (x g : Nat) (mem : x/2 ∈ ids u) (ne : g ≠ x) :
    Segment Nat (ids u) (coeff B) (fun i => i = x/2) :=
  (single B x mem).pass (fun _ _ => oneGood mem) g x ne rfl

theorem linePoint {B : List Nat} {x g : Nat} {mem : x/2 ∈ ids u} {ne : g ≠ x}
    (same : g/2 = x/2) (y : Nat) :
    (line B x g mem ne).point y ↔ y/2 = x/2 := by
  change (y = x ∨ y = g) ↔ _
  omega

def rootNode (B : List Nat) (k : Nat) (hk : k ∈ ids u) (src : source B k = true) :
    Node Nat (ids u) (fun i => i = k) where
  live x := x/2 = k
  tag x := ForestPlain.piece B x
  good := by
    intro x hx
    refine ⟨⟨_,ForestPlain.visible x⟩,?_,?_⟩
    · intro i ne
      have e : i = x/2 := Classical.byContradiction (fun h => ne (ite_eq_right h))
      exact ⟨e.trans hx,(e.trans hx).symm ▸ hk,rfl⟩
    intro i
    simp only [ForestPlain.piece,hx,src,ite_true,digit,sign]
    split <;> first | decide | (split <;> decide)
  sep := by
    intro x y hx hy eq
    apply sourceNe hx hy src
    simpa only [ForestPlain.piece,hx,hy,src,ite_true,digit] using eq k

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  (w : Certificate u sc t z)

include w in
theorem rootPrice {k : Nat} (hk : k ∈ ids u) (src : source t.B k = true) :
    (rootNode t.B k hk src).Price sc z.h ⟨0,-z.time.aux⟩ := by
  intro x hx
  exact ForestPlain.rootEnc w.form x (hx.symm ▸ hk) (hx.symm ▸ src)

include w in
theorem linePrice {x g : Nat} {mem : x/2 ∈ ids u} {ne : g ≠ x}
    (same : g/2 = x/2) (normal : source t.B (x/2) = false) :
    (line t.B x g mem ne).Price sc z.h := by
  apply Node.passPrice
  change ∀ y, y = x → Enc sc (z.h y - -z.h g) (ParityRoute.code
    (digit (x/2) (coeff t.B (x/2))) (ids u))
  intro y eq; subst y
  rw [show z.h x - -z.h g = z.h (2*(x/2)) + z.h (2*(x/2)+1) by
    rcases other (x:=x) rfl same ne.symm with ⟨a,b⟩|⟨a,b⟩ <;> grind]
  exact ForestPlain.normalEnc w.form _ mem normal


abbrev block (u : Input F P) := ParityGrowthWide.block u

/-- This is a witness *constructed* by route below, not data in
ParityGrowthSolve.Certificate. -/
structure Route (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) (i x : Nat) (xs : List Nat) (A : Nat → Prop)
    (a : Segment Nat (ids u) (coeff t.B) A) : Prop where
  pay : a.Price sc z.h
  entry : z.h i + z.h a.b.last = 0
  edge : ParityNonzero.edge t.M t.B t.N i a.b.last
  last : a.f.last = x
  gate : (frame u t.B z.h z.forest).role a.b.last ≠ .plus
  area : ∀ k, A k ↔ k ∈ xs.map (block u)
  point : ∀ y, a.point y ↔ A (y/2)

theorem route {i x : Nat} {xs : List Nat} (p : Way (newUnits u sc w) i xs x)
    (nonempty : xs ≠ []) :
    ∃ A, ∃ a : Segment Nat (ids u) (coeff t.B) A, Route u sc t z i x xs A a := by
  induction p with
  | last => contradiction
  | @next i j js x sj link rest ih =>
    have bj : block u j = j/2 := saved u (t:=t) (z:=z) sj
    change z.forest.parent (block u j) = some i at link
    rw [bj] at link
    obtain ⟨mem,hn,g,edge,_,lt⟩ := w.law.ok _ _ link
    let gate := z.forest.gate (j/2)
    have ne : gate ≠ j := Ne.symm (((plus u t.B z.h z.forest j).mp sj).2.resolve_left
      (by rw [hn]; decide)).2
    have ng : (frame u t.B z.h z.forest).role gate ≠ .plus := by
      intro eq
      have m := ((plus u t.B z.h z.forest gate).mp eq).2
      change gate/2 = j/2 at g
      rw [g] at m
      exact (m.resolve_left (by rw [hn]; decide)).2 rfl
    have diff : i/2 ≠ gate/2 := by
      change gate/2 = j/2 at g
      rw [g]; intro e; rw [e] at lt; omega
    obtain ⟨nz,tight⟩ := (crossing u diff).mp edge
    let a := line t.B j gate mem ne
    have ah : a.Price sc z.h := linePrice w g hn
    have ay (y : Nat) : a.point y ↔ y/2 = j/2 := linePoint g y
    by_cases empty : js = []
    · subst js
      cases rest
      refine ⟨_,a,ah,tight,nz,rfl,ng,?_,ay⟩
      intro k; simp [bj]
    obtain ⟨B,b,v⟩ := ih empty
    have apart : Apart (fun k => k = j/2) B := by
      intro k e h
      have m := higherThan rest ((v.area k).mp h)
      change z.forest.depth (block u j) < z.forest.depth k at m
      rw [bj,e] at m
      omega
    have dis : Apart a.point b.point := fun y m q =>
      apart _ ((ay y).mp m) ((v.point y).mp q)
    refine ⟨_,a.join b apart dis,a.carry b apart dis ah v.pay v.entry,
      tight,nz,v.last,ng,?_,?_⟩
    · intro k
      change k = j/2 ∨ B k ↔ _
      rw [v.area,List.map_cons,List.mem_cons,bj]
    intro y
    change (a.f.live y ∨ b.f.live y) ∨ (b.b.live y ∨ a.b.live y) ↔ y/2 = j/2 ∨ B (y/2)
    rw [←ay,←v.point]
    unfold Segment.point
    grind
#print axioms oneGood
#print axioms linePoint
#print axioms rootPrice
#print axioms linePrice
#print axioms route

end ForestLine
