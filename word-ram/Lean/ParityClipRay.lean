import ParityDial
import ParityClipHistory

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Construct the unbounded formal ray from signs. All shape checks are
on the pre-update state. Hidden tips may have a different scan sign. -/
namespace ParityClipRay
open Lean.Grind ParityLayout ParityBridge ParityBud ParityProjection ParityGuard
  ParityDefect ParityShieldPort ParityProgressSlope ParityProgressWitness
  ParityProgressNext ParityDial ParityExplore ParityPad ParityCode ParityCollision

variable {V K P : Type} [IntModule P] {S : K → V → Bool} {cs : List K}
  {q : K → P} {m : K → Role} {a : V → P} {w : V → Role}
  {i j : V} {δ : P}

def rate : Role → Int
  | .plus => -1
  | .idle => 0
  | .minus => 1

def along (a : V → P) (w : V → Role) (δ : P) (i : V) := move (w i) (a i) δ

theorem affine (x δ : P) (u : Role) : move u x δ = x + rate u • δ := by
  cases u <;> simp only [move,rate] <;> grind

theorem depth_move (S : K → V → Bool) (cs : List K) (q : K → P) (m : K → Role)
    (i : V) (δ : P) :
    depth S (along q m δ) cs i = depth S q cs i + depth S (rate ∘ m) cs i • δ := by
  induction cs with
  | nil => simp only [depth,IntModule.zero_zsmul]; grind
  | cons k ks ih =>
    rw [depth,depth,depth,ih,IntModule.add_zsmul]
    cases e : S k i <;> simp only [along,affine,Function.comp_apply,
      Bool.false_eq_true,↓reduceIte,IntModule.zero_zsmul] <;> grind

theorem sep_move (S : K → V → Bool) (cs : List K) (q : K → P) (m : K → Role)
    (i j : V) (δ : P) :
    sep S (along q m δ) cs i j = sep S q cs i j + sep S (rate ∘ m) cs i j • δ := by
  induction cs with
  | nil => simp only [sep,IntModule.zero_zsmul]; grind
  | cons k ks ih =>
    rw [sep,sep,sep,ih,IntModule.add_zsmul]
    split <;> simp only [along,affine,Function.comp_apply,IntModule.zero_zsmul] <;> grind

def active (S : K → V → Bool) (m : K → Role) (cs : List K) (i : V) :=
  (cs.filter (fun k => S k i && decide (m k ≠ .idle))).map m

theorem net (S : K → V → Bool) (m : K → Role) (cs : List K) (i : V) :
    depth S (rate ∘ m) cs i = ((active S m cs i).map rate).sum := by
  induction cs with
  | nil => simp [depth,active]
  | cons k ks ih =>
    rw [depth,ih]
    cases e : S k i <;> cases f : m k <;> simp [active,e,f,rate]

/-- In a moving block only its maximal cut moves. Outside a moving
block the physical velocity is the endpoint's own sign. -/
def Speed (S : K → V → Bool) (cs : List K) (m : K → Role) (w : V → Role)
    (ρ : V → Role) (i : V) :=
  (active S m cs i = [] ∧ ρ i = w i) ∨
  (∃ s, active S m cs i = [s] ∧ w i = .idle ∧ ρ i = ParityTermination.opp s)

theorem speed {ρ : V → Role} (v : Speed S cs m w ρ i) (a : V → P) (q : K → P) (δ : P) :
    height S cs (along a w δ) (along q m δ) i = move (ρ i) (height S cs a q i) δ := by
  unfold height
  rw [depth_move,net]
  rcases v with ⟨e,r⟩|⟨s,e,z,r⟩
  · rw [r,e]
    cases t : w i <;> simp [along,t,move,IntModule.zero_zsmul] <;> grind
  · rw [e,r]
    cases s <;> simp [along,z,move,rate,ParityTermination.opp] <;> grind

theorem no_cut (fixed : ∀ k ∈ cs, S k i ≠ S k j → m k = .idle) :
    sep S (rate ∘ m) cs i j = 0 := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [sep,ih (fun _ h => fixed _ (List.mem_cons_of_mem _ h))]
    split
    · rfl
    · simp [fixed k List.mem_cons_self (by assumption),rate]

theorem sep_append (m : K → Role) (S : K → V → Bool) (i j : V) (c d : List K) :
    sep S (rate ∘ m) (c++d) i j = sep S (rate ∘ m) c i j + sep S (rate ∘ m) d i j := by
  induction c with
  | nil => simp [sep]
  | cons k ks ih => rw [List.cons_append,sep,sep,ih]; omega

theorem one_cut (m : K → Role) {k : K} (mem : k ∈ cs) (nd : cs.Nodup)
    (cross : ∀ l ∈ cs, S l i ≠ S l j ↔ l = k) :
    sep S (rate ∘ m) cs i j = rate (m k) := by
  induction cs with
  | nil => simp at mem
  | cons l cs ih =>
    rcases List.mem_cons.mp mem with rfl|inTail
    · have h := (cross _ List.mem_cons_self).mpr rfl
      rw [sep,if_neg h]
      have aux : sep S (rate ∘ m) cs i j = 0 := by
        apply no_cut
        intro s sm ne
        have eq := (cross _ (List.mem_cons_of_mem _ sm)).mp ne
        exact False.elim ((List.nodup_cons.mp nd).1 (eq ▸ sm))
      simp [aux]
    · have h : S l i = S l j := by
        apply Classical.byContradiction
        intro e
        have := (cross _ List.mem_cons_self).mp e
        exact (List.nodup_cons.mp nd).1 (this.symm ▸ inTail)
      rw [sep,if_pos h,ih inTail (List.nodup_cons.mp nd).2
        (fun _ e => cross _ (List.mem_cons_of_mem _ e))]
      simp

theorem balance {k : K} (z : rate (w i) + rate (w j) = rate (m k))
    (df : a i + a j = q k) (δ : P) :
    along a w δ i + along a w δ j = along q m δ k := by
  unfold along
  rw [affine,affine,affine,←z,IntModule.add_zsmul]
  grind

theorem conserve (z : rate (w i) + rate (w j) = 0) (a : V → P) (δ : P) :
    along a w δ i + along a w δ j = a i + a j := by
  unfold along
  rw [affine,affine]
  have e := IntModule.add_zsmul (rate (w i)) (rate (w j)) δ
  rw [z,IntModule.zero_zsmul] at e
  grind

theorem stationary (z : rate (w i) + rate (w j) = sep S (rate ∘ m) cs i j)
    (a : V → P) (q : K → P) (δ : P) :
    along a w δ i + along a w δ j - sep S (along q m δ) cs i j =
      a i + a j - sep S q cs i j := by
  unfold along
  rw [affine,affine]
  have eq := sep_move S cs q m i j δ
  rw [←z,IntModule.add_zsmul] at eq
  unfold along at eq
  grind

omit [IntModule P]
variable {F Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {u : Input F P} {p : Panel F Q} {d : Settings Q} {v c : Nat → Role}

/-- The datum v is the signed vertex motion, c the signed cut motion.
A plus sign means subtraction, including on a decreasing cut. -/
structure Signs (u : Input F P) (p : Panel F Q) (d : Settings Q)
    (v c : Nat → Role) : Prop where
  rows : p.D++p.U = dr (d.ds.map d.t)
  cols : p.E++p.W = dc (d.ds.map d.t)
  cuts : p.dual.cs = d.ds++d.us++d.zs
  buds : ∀ i ∈ d.buds, ∀ j ∈ d.buds, p.g.block i = p.g.block j → i = j
  orderedRows : ParityLocalPivot.ordered d.other
  /- Static memberships of normal cuts and maximal source cuts. -/
  real : ∀ k ∈ d.ds++d.us, ∀ e ∈ lines u, p.dual.S k e.1 = p.dual.S k e.2
  unique : d.ds.Nodup
  dummy : ∀ k ∈ d.ds++d.us, ∀ j ∈ d.ds,
      (p.dual.S k (d.t j).1 ≠ p.dual.S k (d.t j).2 ↔ k = j)
  outside : ∀ k ∈ d.us, k ∉ d.ds
  normal : ∀ k ∈ d.ds, ∀ e ∈ lines u, single p.B e = true → p.dual.S k e.1 = false
  sparse : ∀ k ∈ d.us, ((lines u).filter (fun e => single p.B e && p.dual.S k e.1)).length ≤ 1
  separate : ∀ e ∈ lines u, single p.B e = true →
    (d.us.filter (fun k => p.dual.S k e.1)).length ≤ 1
  df3 : ∀ k ∈ d.ds, p.dual.h (d.t k).1 + p.dual.h (d.t k).2 = p.dual.q k
  /- Dummy, real and exposed source signs. -/
  balance : ∀ k ∈ d.ds, rate (v (d.t k).1) + rate (v (d.t k).2) = rate (c k)
  held : ∀ k ∈ d.zs, c k = .idle
  raise : ∀ k ∈ d.us, c k = .minus
  pair : ∀ e ∈ lines u, single p.B e = false → rate (v e.1) + rate (v e.2) = 0
  source : ∀ e ∈ lines u, single p.B e = true → ∀ i, i = e.1 ∨ i = e.2 →
    v i = if (d.us.filter (fun k => p.dual.S k e.1)).isEmpty then .plus else .idle
  /- Only old, negative normal units impose a cap. -/
  capList : d.caps = (d.ds.filter (fun k => decide (c k = .plus))).map p.dual.q
  positive : ∀ k ∈ d.ds, c k = .plus → 0 < p.dual.q k
  speed : ∀ i, Speed p.dual.S p.dual.cs c v d.velocity i
  link : ∀ i j, p.M i j ≠ 0 → p.g.block i = p.g.block j →
    (∃ k ∈ d.ds, (i,j) = d.t k) ∨
    (rate (v i) + rate (v j) = 0 ∧
      ∀ k ∈ p.dual.cs, p.dual.S k i ≠ p.dual.S k j → c k = .idle)
  /- Boundary conditions for the current table. -/
  axes : (∀ i ∈ X p, p.g.pos i = true) ∧ (∀ j ∈ Y p, p.g.pos j = false)
  covered : ∀ i j, p.M i j ≠ 0 → Outside p.g i j → i ∈ p.pts ∧ j ∈ p.pts
  exposed : ∀ i ∈ p.pts, d.velocity i = p.g.role i
  live : ∀ y ∈ p.pts, p.g.role y = .plus → y ∈ axis p
  donor : ∀ b ∈ d.buds, b ∈ dr (d.ds.map d.t) ∨ b ∈ dc (d.ds.map d.t)
  bare : ∀ b ∈ d.buds, ∀ k ∈ p.dual.cs, p.dual.S k b = false
  fixed : ∀ b ∈ d.buds, ∀ i, p.g.block i = p.g.block b → i ≠ b → v i = .idle
  freeze : ∀ b ∈ d.buds, ∀ i j, p.g.block i = p.g.block b →
    p.g.block j = p.g.block b → i ≠ b → j ≠ b →
    ∀ k ∈ p.dual.cs, p.dual.S k i ≠ p.dual.S k j → c k = .idle

theorem motion (z : Signs u p d v c) (δ : Q) :
    Motion (lines u) p.B p.dual.S d.ds d.us d.zs d.t p.dual.h (along p.dual.h v δ)
      p.dual.q (along p.dual.q c δ) δ := by
  refine ⟨z.real,z.unique,z.dummy,z.outside,z.normal,z.sparse,z.separate,z.df3,
    fun k h => balance (z.balance k h) (z.df3 k h) _,?_,?_,
    fun e h s => conserve (z.pair e h s) _ _,?_⟩
  · intro k h
    simp [along,z.held k h,move]
  · intro k h
    simp [along,z.raise k h,move]
  · intro e m s x hx
    rw [along,z.source e m s x hx]
    split <;> rfl

theorem paired (z : Signs u p d v c) {k : Nat} (hk : k ∈ d.ds) :
    sep p.dual.S (rate ∘ c) p.dual.cs (d.t k).1 (d.t k).2 = rate (c k) := by
  have main := one_cut c hk z.unique (i:=(d.t k).1) (j:=(d.t k).2)
    (S:=p.dual.S) (fun l m => z.dummy l (List.mem_append_left _ m) k hk)
  have first : sep p.dual.S (rate ∘ c) d.us (d.t k).1 (d.t k).2 = 0 := by
    apply no_cut
    intro j m ne
    have eq := (z.dummy j (List.mem_append_right _ m) k hk).mp ne
    exact False.elim (z.outside j m (eq.symm ▸ hk))
  rw [z.cuts,sep_append,sep_append,main,first,
    no_cut (fun j m _ => z.held j m)]
  simp

theorem inside (z : Signs u p d v c) {i j : Nat}
    (nz : p.M i j ≠ 0) (same : ¬ Outside p.g i j) :
    rate (v i) + rate (v j) = sep p.dual.S (rate ∘ c) p.dual.cs i j := by
  rcases z.link i j nz (Classical.byContradiction same) with ⟨k,h,e⟩|⟨a,b⟩
  · have x : i = (d.t k).1 := congrArg Prod.fst e
    have y : j = (d.t k).2 := congrArg Prod.snd e
    rw [x,y,z.balance k h,paired z h]
  · exact a.trans (no_cut b).symm

theorem caps (z : Signs u p d v c) {k : Nat} (m : k ∈ p.dual.cs) (l : c k = .plus) :
    p.dual.q k ∈ d.caps := by
  rw [z.cuts] at m
  rw [z.capList]
  refine List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨?_,by simp [l]⟩,rfl⟩
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp h with u|u
    · exact u
    · rw [z.raise _ u] at l; contradiction
  · rw [z.held _ h] at l; contradiction

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

def ray (h : Valid u p) (z : Signs u p d v c) :
    Ray (lines u) p.B p.dual.S d.t d.ds d.us d.zs p.g p.dual.h p.dual.q
      d.caps d.velocity p.M where
  vert := along p.dual.h v
  cut := along p.dual.q c
  motion := fun δ _ => motion z δ
  nonneg := by rw [←z.cuts]; exact p.dual.nonneg
  positive := by
    rw [z.capList]
    intro _ m
    obtain ⟨k,kf,rfl⟩ := List.mem_map.mp m
    obtain ⟨hk,s⟩ := List.mem_filter.mp kf
    exact z.positive k hk (_root_.of_decide_eq_true s)
  prices := by
    rw [←z.cuts]
    intro δ hp k m
    cases b : c k with
    | plus => exact .inr ⟨caps z m b,by simp [along,b,move]⟩
    | idle => left; simp [along,b,move]
    | minus => left; simp [along,b,move]; grind
  speed := by
    rw [←z.cuts]
    intro δ _ i
    rw [h.initial]
    exact speed (z.speed i) _ _ _
  contact := by
    intro i j nz out
    obtain ⟨x,y⟩ := z.covered i j nz out
    exact ⟨z.exposed i x,z.exposed j y⟩
  localDF := by
    rw [←z.cuts]
    intro i j nz _
    obtain ⟨x,y⟩ := h.support i j nz
    exact p.dual.feasible i j (.inl ⟨x,y,nz⟩)
  internal := by
    rw [←z.cuts]
    intro δ _ i j nz eq
    exact stationary (inside z nz eq) _ _ _

theorem geometry (h : Valid u p) (z : Signs u p d v c) :
    ParityClip.Geometry (ray h z) d.buds p.pts (X p) (Y p) := by
  constructor
  · intro i j nz
    obtain ⟨x,y⟩ := h.support _ _ nz
    exact ⟨x,y,z.axes.1 _ x,z.axes.2 _ y⟩
  · intro i j _ ext k km a
    rw [←z.cuts] at km
    exact Bool.eq_false_iff.mpr (fun b => ext (h.confined k km i j a b))
  · intro b hb
    rcases z.donor _ hb with x|y
    · have left := z.axes.1 b (List.mem_append_right _ (z.rows.symm ▸ x))
      rw [if_pos left]
      exact x
    have right := z.axes.2 b (List.mem_append_right _ (z.cols.symm ▸ y))
    simp only [right,Bool.false_eq_true,↓reduceIte]
    exact y
  · rw [←z.cuts]
    exact z.bare
  · intro i m s
    rcases List.mem_append.mp (z.live i m s) with x|y
    · rw [if_pos (z.axes.1 _ x)]; exact x
    · simp only [z.axes.2 i y,Bool.false_eq_true,↓reduceIte]; exact y
  · exact fun _ m plus => (z.exposed _ m).trans plus
  · intro δ _ b hb i l n
    change along p.dual.h v δ i = _
    rw [along,z.fixed b hb i l n,move]
  · intro δ _ b hb i j l r x y k km ne
    rw [←z.cuts] at km
    change along p.dual.q c δ k = _
    rw [along,z.freeze b hb i j l r x y k km ne,move]

/-- A constructive dial setup. No feasible affine extension or change
on a projected entry is part of the supplied data. -/
def setup (h : Valid u p) (z : Signs u p d v c) : Setup u p d :=
  ⟨z.rows,z.cols,z.cuts,z.buds,z.orderedRows,ray h z,geometry h z⟩

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem front (h : Valid u p) (z : Signs u p d v c) :
    ParityClipGraft.Front p.g p.pts p.M := by
  intro i j nz
  obtain ⟨x,y⟩ := h.support _ _ nz
  exact ⟨z.axes.1 _ x,z.axes.2 _ y,z.covered _ _ nz⟩

theorem prices (h : Valid u p) (z : Signs u p d v c) (x : Q) :
    ParityClipGraft.Prices (advance p.g x) p.pts p.dual.S p.dual.cs
      ((ray h z).vert x) ((ray h z).cut x) := by
  constructor
  · intro i m
    change move (p.g.role i) (p.g.h i) x =
      height p.dual.S p.dual.cs (along p.dual.h v x) (along p.dual.q c x) i
    rw [speed (z.speed i),z.exposed i m,h.initial]
  · intro i _ j _ out k km a
    exact Bool.eq_false_iff.mpr (fun b => out (h.confined k km i j a b))

variable [DecidableEq Q] [DecidableLE Q] [DecidableEq F]

theorem fire (s : Scalars Q) (even : u.m % 2 = 0)
    (h : Valid u p) (base : Basis (matrix u) u.rows p.B)
    (pos : 0 < defect p.B (lines u)) (one : meet p = none) (two : discover p = none)
    (z : Signs u p d v c) : ∃ x, delta p d s = some x ∧ Fired (setup h z) x :=
  actual s even h base pos one two (setup h z)

#print axioms affine
#print axioms depth_move
#print axioms sep_move
#print axioms net
#print axioms speed
#print axioms no_cut
#print axioms sep_append
#print axioms one_cut
#print axioms balance
#print axioms conserve
#print axioms stationary
#print axioms motion
#print axioms paired
#print axioms inside
#print axioms caps
#print axioms geometry
#print axioms front
#print axioms prices
#print axioms fire
end ParityClipRay
