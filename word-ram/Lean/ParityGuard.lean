import ParityInner
import ParityRoute

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Phase-local construction of the trial scan, §A.4.

Only inter-block positions are inspected. Pads outside the active row/column
rectangle can be set to zero. "plus" denotes sending endpoints, "idle" neutral
endpoints. The old trace's uniqueness requirement applies only to plus/plus.
For plus/idle a weaker argument suffices, even if several idle endpoints have
exactly the same price as a sender. All times are doubled.
-/

namespace ParityGuard
open Lean.Grind ParityProjection

inductive Role where
  | plus | idle | minus
  deriving DecidableEq

structure Frame (V K P : Type) where
  block : V → K
  pos : V → Bool
  role : V → Role
  h : V → P

variable {V K P F : Type}
def Outside (g : Frame V K P) (i j : V) := g.block i ≠ g.block j
def Strong (g : Frame V K P) (i j : V) :=
  Outside g i j ∧ g.role i = .plus ∧ g.role j = .plus

/-- Only sending endpoints have injective heights. -/
def Unique (g : Frame V K P) : Prop :=
  ∀ i j, g.role i = .plus → g.role j = .plus → g.h i = g.h j → i = j

section Paths
open ParityRoute

/-- Static decomposition of the sender heights at one search boundary.
   'value' reads the doubled perturbation after a common shift. External
   sources have signed digits ±1, normal lines ±2. Inside a reconstruction
   the only unmarked unit allowed is the common root at depth zero. -/
structure Paths (g : Frame V K P) (L : Type) where
  ls : List L
  coeff : V → L → Int
  value : P → Int
  owner : L → K
  depth : K → Nat
  bounded : ∀ x, g.role x = .plus → small (coeff x)
  price : ∀ x, g.role x = .plus → code (coeff x) ls = value (g.h x)
  ancestors : ∀ x, g.role x = .plus → ∀ i ∈ ls, coeff x i ≠ 0 →
      owner i ≠ g.block x → depth (owner i) < depth (g.block x)
  endpoint : ∀ x, g.role x = .plus →
      (∃ i ∈ ls, owner i = g.block x ∧ coeff x i ≠ 0) ∨
      (depth (g.block x) = 0 ∧ ∀ k, depth k = 0 → k = g.block x)
  outlet : ∀ x y, g.role x = .plus → g.role y = .plus → g.block x = g.block y →
      (∀ i ∈ ls, owner i = g.block x → coeff x i = coeff y i) → x = y

variable {L : Type} {b : Frame V K P} {x y : V}

theorem matching_support (p : Paths b L) (hx : b.role x = .plus)
    (hy : b.role y = .plus) (h : b.h x = b.h y) :
    ∀ i ∈ p.ls, p.coeff x i = p.coeff y i := by
  have hd : code (p.coeff x) p.ls - code (p.coeff y) p.ls = 0 := by
    rw [p.price x hx,p.price y hy,h]; omega
  exact fun i hi => same_digit hi (p.bounded x hx) (p.bounded y hy) hd (zero_shift p.ls i)

theorem same_terminal (p : Paths b L) (hx : b.role x = .plus)
    (hy : b.role y = .plus) (h : b.h x = b.h y)
    (hle : p.depth (b.block y) ≤ p.depth (b.block x)) : b.block x = b.block y := by
  by_cases he : b.block x = b.block y
  · exact he
  rcases p.endpoint x hx with ⟨i,hi,ho,hn⟩|⟨hz,hu⟩
  · rw [matching_support p hx hy h i hi] at hn
    have lt := p.ancestors y hy i hi hn (by rwa [ho])
    rw [ho] at lt
    omega
  · exact (hu _ (show p.depth (b.block y) = 0 by omega)).symm

/-- No global uniqueness assumption: equal heights give equal digits and
hence equal terminal units; the local outlet condition then identifies x. -/
theorem unique_from_paths (p : Paths b L) : Unique b := by
  intro x y hx hy he
  apply p.outlet x y hx hy
  · rcases Nat.le_total (p.depth (b.block y)) (p.depth (b.block x)) with hl|hr
    · exact same_terminal p hx hy he hl
    · exact (same_terminal p hy hx he.symm hr).symm
  · exact fun i hi _ => matching_support p hx hy he i hi

end Paths

def incoming (A : V → V → F) (e : Op V) :=
  if e.row then A e.d e.r else A e.r e.d

variable [DecidableEq V] [Field F]
variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P]

/-- The ingredients supplied by the completed empty search.
    In particular incoming is checked only in the initial matrix. -/
structure Ready (g : Frame V K P) (A : V → V → F) (e : Op V) : Prop where
  block : g.block e.d = g.block e.y
  outward : Outside g e.r e.d
  rsend : g.role e.r = .plus
  ysend : g.role e.y = .plus
  tight : g.h e.r + g.h e.d = 0
  higher : g.h e.d < g.h e.y
  nz : incoming A e ≠ 0

/-- DF2 on all distinct-block entries, with local heights. -/
def Feasible (g : Frame V K P) (A : V → V → F) : Prop :=
  ∀ i j, Outside g i j → A i j ≠ 0 → 0 ≤ g.h i + g.h j

def Same (g : Frame V K P) (A B : V → V → F) : Prop :=
  ∀ i j, Outside g i j → g.h i + g.h j ≤ 0 → B i j = A i j

variable {g : Frame V K P} {A B : V → V → F} {e : Op V}
    {es : List (Op V)} {i j : V}

omit [DecidableEq V] [OrderedAdd P] in
theorem same_feasible (ha : Feasible g A) (hb : Same g A B) : Feasible g B := by
  intro i j ho hn
  have h1 := ha i j ho
  have h2 := hb i j ho
  grind

omit [DecidableEq V] in
theorem same_ready (hb : Same g A B) (he : Ready g A e) : Ready g B e := by
  have eq : incoming B e = incoming A e := by
    have ho := he.outward
    have ht := he.tight
    unfold Outside at ho
    unfold incoming
    split
    · exact hb e.d e.r (by unfold Outside; grind) (by grind)
    · exact hb e.r e.d he.outward (by grind)
  exact {he with nz := eq ▸ he.nz}

/-- C(i,y) can change only when the donor C(i,d) is nonzero.
    The conclusion does not require any sender injectivity. -/
theorem donor (A : V → V → F) (e : Op V) (hc : col A e i j ≠ A i j) :
    j = e.y ∧ A i e.d ≠ 0 := by
  unfold col at hc
  split at hc
  · rename_i h
    exact ⟨h, by intro hz; rw [hz] at hc; grind⟩
  · exact False.elim (hc rfl)

theorem delay (ha : Feasible g A) (he : Ready g A e) (ho : Outside g i j)
    (hc : perform A e i j ≠ A i j) :
    atTime g.h e ≤ g.h i + g.h j := by
  have hs := he.block
  unfold Outside at ho
  unfold atTime
  cases hr : e.row <;> simp only [perform,hr,Bool.false_eq_true,↓reduceIte] at hc
  · obtain ⟨hy,hn⟩ := donor A e hc
    have := ha i e.d (by unfold Outside; grind) hn
    grind
  · obtain ⟨hy,hn⟩ := donor (i:=j) (j:=i) (turn A) e hc
    have := ha e.d j (by unfold Outside; grind) hn
    grind

theorem stable_step (ha : Feasible g A) (he : Ready g A e) :
    Same g A (perform A e) := by
  intro i j ho ht
  by_cases h : perform A e i j = A i j
  · exact h
  have := delay ha he ho h
  unfold atTime at this
  have := he.higher
  grind

omit [DecidableEq V] in
theorem sender_tie (hu : Unique g) (he : Ready g A e)
    (hs : g.role i = .plus) (ht : g.h i + g.h e.d = 0) : i = e.r := by
  have := he.tight
  exact hu _ _ hs he.rsend (by grind)

omit [DecidableEq V] in
theorem legal_step (hu : Unique g) (ha : Feasible g A) (he : Ready g A e) :
    Legal g.h (Strong g) A e := by
  have nz := he.nz
  have heq := he.block
  cases hr : e.row <;> simp only [Legal,incoming,hr,Bool.false_eq_true,↓reduceIte] at nz ⊢
  · refine ⟨nz, he.tight, ?_⟩
    intro i hi hn
    have h := hi.1
    unfold Outside at h
    exact ⟨ha i e.d (by unfold Outside; grind) hn, sender_tie hu he hi.2.1⟩
  · refine ⟨nz, he.tight, ?_⟩
    intro i hi hn
    have h := hi.1
    unfold Outside at h
    have ht := ha e.d i (by unfold Outside; grind) hn
    exact ⟨by grind, sender_tie hu he hi.2.2⟩

def Ordered (g : Frame V K P) (ops : List (Op V)) :=
  ops.Pairwise (fun a b => atTime g.h a ≤ atTime g.h b)

theorem ready_tail (ha : Feasible g A) (h : ∀ f ∈ e::es, Ready g A f) :
    Feasible g (perform A e) ∧ ∀ f ∈ es, Ready g (perform A e) f := by
  have hb := stable_step ha (h e List.mem_cons_self)
  exact ⟨same_feasible ha hb,
    fun f hf => same_ready hb (h f (List.mem_cons_of_mem e hf))⟩

theorem make_trace (hu : Unique g) (ha : Feasible g A)
    (h : ∀ f ∈ es, Ready g A f) (hs : Ordered g es) :
    Trace g.h (Strong g) A es := by
  induction es generalizing A with
  | nil => exact .nil _
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb,hr⟩ := ready_tail ha h
    exact .cons (legal_step hu ha (h e List.mem_cons_self)) head (ih hb hr tail)

theorem run_preserves (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f) :
    Same g A (runAll A es) := by
  induction es generalizing A with
  | nil => intro i j _ _; rfl
  | cons e es ih =>
    obtain ⟨hb,hr⟩ := ready_tail ha h
    intro i j ho ht
    exact (ih hb hr i j ho ht).trans (stable_step ha (h e List.mem_cons_self) i j ho ht)

/-- If a position is earlier than all remaining operations, it is fixed.
    This includes the mixed-sign (+,0) price class. -/
theorem weak_earlier (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f)
    (ho : Outside g i j) (hl : ∀ f ∈ es, g.h i + g.h j < atTime g.h f) :
    runAll A es i j = A i j := by
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hb,hr⟩ := ready_tail ha h
    change runAll (perform A e) es i j = _
    rw [ih hb hr (fun f hf => hl _ (List.mem_cons_of_mem e hf))]
    by_cases hc : perform A e i j = A i j
    · exact hc
    have := delay ha (h e List.mem_cons_self) ho hc
    have := hl e List.mem_cons_self
    grind

variable [DecidableLE P]

theorem weak_clip (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f)
    (hs : Ordered g es) (u : P) (ho : Outside g i j) (ht : g.h i + g.h j ≤ u) :
    trial g.h u A es i j = runAll A es i j := by
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb,hr⟩ := ready_tail ha h
    rw [trial]
    split
    · exact ih hb hr tail
    · rename_i hm
      apply Eq.symm
      apply weak_earlier ha h ho
      intro f hf
      rcases List.mem_cons.mp hf with heq|hf
      · subst f; grind
      · have := head f hf; grind

theorem trial_preserves (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f) (u : P) :
    Same g A (trial g.h u A es) := by
  induction es generalizing A with
  | nil => intro i j _ _; rfl
  | cons e es ih =>
    rw [trial]
    split
    · obtain ⟨hb,hr⟩ := ready_tail ha h
      intro i j ho ht
      exact (ih hb hr i j ho ht).trans (stable_step ha (h e List.mem_cons_self) i j ho ht)
    · intro i j _ _; rfl

section Timing
/-- For (+,+) the doubled candidate time is the height sum; for (+,0)
or (0,+) it is twice the height sum. A zero slack is not a future event. -/
def Converging (b : Frame V K P) (x y : V) :=
    ((b.role x = .plus ∧ b.role y = .plus) ∨
     (b.role x = .plus ∧ b.role y = .idle) ∨
     (b.role x = .idle ∧ b.role y = .plus))

def Candidate (b : Frame V K P) (x y : V) :=
  Outside b x y ∧ 0 < b.h x + b.h y ∧ Converging b x y

def deadline (b : Frame V K P) (x y : V) : P :=
  let s := b.h x + b.h y
  if b.role x = .plus ∧ b.role y = .plus then s else s + s

/-- The cap predicate represents the times imposed by negative blocks or the
reconstruction parent. It can also be empty. -/
def Fires (b : Frame V K P) (cap : P → Prop) (D : V → V → F) (t : P) :=
  cap t ∨ ∃ x y, Candidate b x y ∧ deadline b x y = t ∧ D x y ≠ 0

def First (b : Frame V K P) (cap : P → Prop) (D : V → V → F) (t : P) :=
  Fires b cap D t ∧ ∀ s, Fires b cap D s → t ≤ s

omit [DecidableLE P] [DecidableEq V] in
theorem visible (hc : Candidate g i j) :
    g.h i + g.h j ≤ deadline g i j := by
  have := hc.2.1
  unfold deadline
  dsimp
  split <;> grind

theorem fires_same (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f)
    (hs : Ordered g es) (cap : P → Prop) {u t : P} (htu : t ≤ u) :
    Fires g cap (trial g.h u A es) t ↔ Fires g cap (runAll A es) t := by
  have same (i j : V) (hc : Candidate g i j) (ht : deadline g i j = t) :
      trial g.h u A es i j = runAll A es i j :=
    weak_clip ha h hs u hc.1 (by have := visible hc; grind)
  constructor
  · rintro (hcap | ⟨x,y,hc,ht,hne⟩)
    · exact Or.inl hcap
    · exact Or.inr ⟨x,y,hc,ht,by rwa [← same x y hc ht]⟩
  · rintro (hcap | ⟨x,y,hc,ht,hne⟩)
    · exact Or.inl hcap
    · exact Or.inr ⟨x,y,hc,ht,by rwa [same x y hc ht]⟩

theorem first_same (ha : Feasible g A) (h : ∀ f ∈ es, Ready g A f)
    (hs : Ordered g es) (cap : P → Prop) {u t : P} (htu : t ≤ u) :
    First g cap (trial g.h u A es) t ↔ First g cap (runAll A es) t := by
  have eq := fires_same ha h hs cap htu
  constructor
  · rintro ⟨he,hmin⟩
    refine ⟨eq.mp he, ?_⟩
    intro s hf
    by_cases hsu : s ≤ u
    · exact hmin s ((fires_same ha h hs cap hsu).mpr hf)
    · grind
  · rintro ⟨he,hmin⟩
    refine ⟨eq.mpr he, ?_⟩
    intro s hf
    by_cases hsu : s ≤ u
    · exact hmin s ((fires_same ha h hs cap hsu).mp hf)
    · grind
end Timing

section Advance

def Closed (b : Frame V K P) (D : V → V → F) : Prop :=
  ∀ x y, Outside b x y → Converging b x y → b.h x + b.h y = 0 → D x y = 0

def move (s : Role) (h δ : P) : P :=
  match s with
  | .plus => h - δ
  | .idle => h
  | .minus => h + δ

def advance (b : Frame V K P) (δ : P) : Frame V K P :=
  { b with h := fun x => move (b.role x) (b.h x) δ }

omit [DecidableEq V] [DecidableLE P] [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem closed_same (hc : Closed g A) (hs : Same g A B) : Closed g B := by
  intro i j ho hm ht
  exact (hs i j ho (by grind)).trans (hc i j ho hm ht)

omit [DecidableEq V] [DecidableLE P] in
theorem retreat {δ : P} (hp : 0 < δ) (hb : 0 ≤ g.h i + g.h j)
    (hm : ¬ Converging g i j) : 0 ≤ (advance g δ).h i + (advance g δ).h j := by
  cases hi : g.role i <;> cases hj : g.role j <;>
    simp [advance,move,hi,hj,Converging] at hm ⊢ <;> grind

omit [DecidableEq V] [DecidableLE P] in
theorem converging_time {δ : P} (hm : Converging g i j) :
    (δ+δ ≤ deadline g i j ↔ 0 ≤ (advance g δ).h i + (advance g δ).h j) ∧
    (deadline g i j = δ+δ ↔ (advance g δ).h i + (advance g δ).h j = 0) := by
  rcases hm with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ <;>
    simp [advance,move,hi,hj,deadline] <;> grind

omit [DecidableEq V] [DecidableLE P] in
theorem update_feasible (ha : Feasible g A) (hc : Closed g A) {δ : P} (hp : 0 < δ)
    {cap : P → Prop} (hf : First g cap A (δ+δ)) : Feasible (advance g δ) A := by
  intro i j ho hn
  change Outside g i j at ho
  have hb := ha i j ho hn
  by_cases hm : Converging g i j
  · have hz : g.h i + g.h j ≠ 0 := fun eq => hn (hc i j ho hm eq)
    exact (converging_time hm).1.mp
      (hf.2 _ (.inr ⟨i,j,⟨ho,by grind,hm⟩,rfl,hn⟩))
  · exact retreat hp hb hm

omit [DecidableEq V] [DecidableLE P] in
theorem update_opens {δ : P} {cap : P → Prop} (hf : Fires g cap A (δ+δ))
    (hnc : ¬ cap (δ+δ)) : ¬ Closed (advance g δ) A := by
  obtain ⟨i,j,hc,he,hn⟩ := hf.resolve_left hnc
  exact fun h => hn (h _ _ hc.1 hc.2.2 ((converging_time hc.2.2).2.mp he))

end Advance

section Compile
variable [DecidableEq K] [DecidableEq F] [DecidableEq P]

/-- Geometric possibilities before reading any entries. The list ds indexes
negative buds in positive blocks, endpoints supplies the active outlet list.
Cost analysis may replace this specification by indexed lookup. -/
def create (b : Frame V K P) (d r y : V) : Op V :=
  ⟨b.pos d,d,y,r⟩

/-- Implementations can use one dictionary keyed by block and one keyed
by height. For the executable specification we also provide a list lookup. -/
structure Index (V K P : Type) where
  bud : K → Option V
  sender : P → Option V

def byList (b : Frame V K P) (ds pts : List V) : Index V K P where
  bud k := ds.find? (fun d => decide (b.block d = k))
  sender p := pts.find? (fun r => decide (b.role r = .plus ∧ b.h r = p))

def Covers (b : Frame V K P) (idx : Index V K P) (ds pts : List V) :=
  (∀ d ∈ ds, idx.bud (b.block d) = some d) ∧
  (∀ r ∈ pts, b.role r = .plus → idx.sender (b.h r) = some r)

omit [DecidableEq V] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableLE P] in
theorem find_unique {p : V → Bool} {x : V} {xs : List V}
    (hx : x ∈ xs) (hp : p x = true) (hu : ∀ y ∈ xs, p y = true → y = x) :
    xs.find? p = some x := by
  cases ht : xs.find? p with
  | none => exact False.elim ((List.find?_eq_none.mp ht) x hx hp)
  | some y => rw [hu y (List.mem_of_find?_eq_some ht) (List.find?_some ht)]

omit [DecidableEq V] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableLE P] in
theorem covered (hu : Unique g) (ds pts : List V)
    (hb : ∀ d ∈ ds, ∀ e ∈ ds, g.block d = g.block e → d = e) :
    Covers g (byList g ds pts) ds pts := by
  constructor
  · intro d hd
    apply find_unique hd (by simp)
    intro u h hm
    exact hb u h d hd (_root_.of_decide_eq_true hm)
  · intro r hr hs
    apply find_unique hr (by simp [hs])
    intro u _ hm
    have ⟨hp,eq⟩ := _root_.of_decide_eq_true hm
    exact hu u r hp hs eq

def pick (b : Frame V K P) (idx : Index V K P) (y : V) : Option (Op V) := do
  let d ← idx.bud (b.block y)
  let r ← idx.sender (-b.h d)
  return create b d r y

def eligible (b : Frame V K P) (D : V → V → F) (e : Op V) : Bool :=
  decide (b.pos e.d = b.pos e.y ∧ b.pos e.d ≠ b.pos e.r ∧
          b.block e.d = b.block e.y ∧ b.block e.r ≠ b.block e.d ∧
          b.role e.r = .plus ∧ b.role e.y = .plus ∧ b.role e.d = .minus ∧
          b.h e.r + b.h e.d = 0 ∧ ¬ b.h e.y ≤ b.h e.d ∧ incoming D e ≠ 0)

def earlierEq (b : Frame V K P) (a c : Op V) :=
  decide (atTime b.h a ≤ atTime b.h c)

def schedule (b : Frame V K P) (D : V → V → F) (idx : Index V K P) (pts : List V) :=
  ((pts.filterMap (pick b idx)).filter (eligible b D)).mergeSort (earlierEq b)

omit [DecidableEq V] [OrderedAdd P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] in
theorem slots (g : Frame V K P) (A : V → V → F) (idx : Index V K P) (pts : List V) :
    (schedule g A idx pts).length ≤ pts.length := by
  rw [schedule, List.length_mergeSort]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filterMap_le _ _)

omit [DecidableEq V] [OrderedAdd P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] in
theorem listed {idx : Index V K P} {pts : List V} :
    e ∈ schedule g A idx pts ↔
      (∃ y ∈ pts, pick g idx y = some e) ∧ eligible g A e = true := by
  simp only [schedule,List.mem_mergeSort,List.mem_filter,List.mem_filterMap]

omit [DecidableEq V] [OrderedAdd P] in
theorem scheduled_ready (idx : Index V K P) (pts : List V) :
    ∀ f ∈ schedule g A idx pts, Ready g A f := by
  intro f hf
  obtain ⟨_,he⟩ := listed.mp hf
  unfold eligible at he
  obtain ⟨_,_,hb,ho,hr,hy,_,ht,hp,hn⟩ := _root_.of_decide_eq_true he
  exact ⟨hb,ho,hr,hy,ht,by grind,hn⟩

omit [DecidableEq V] [OrderedAdd P] in
theorem scheduled_order (b : Frame V K P) (D : V → V → F) (idx : Index V K P) (pts : List V) :
    Ordered b (schedule b D idx pts) := by
  have ht : ∀ a c d, earlierEq b a c = true → earlierEq b c d = true →
      earlierEq b a d = true := by
    simp only [earlierEq,decide_eq_true_eq]
    intros; grind
  have hh : ∀ a c, (earlierEq b a c || earlierEq b c a) = true := by
    simp only [earlierEq,Bool.or_eq_true,decide_eq_true_eq]
    intros; grind
  have h := List.pairwise_mergeSort ht hh ((pts.filterMap (pick b idx)).filter (eligible b D))
  simpa only [earlierEq,decide_eq_true_eq,Ordered,schedule] using h

/-- All matrix-dependent hypotheses are checked at the initial snapshot.
No legal-step, trace, or validity hypothesis on intermediate states remains. -/
theorem admissible (hu : Unique g) (ha : Feasible g A) (idx : Index V K P) (pts : List V) :
    let ops := schedule g A idx pts
    Trace g.h (Strong g) A ops ∧
    Feasible g (runAll A ops) ∧ Same g A (runAll A ops) ∧
    ∀ u, Feasible g (trial g.h u A ops) ∧ Same g A (trial g.h u A ops) := by
  have hr := scheduled_ready (g:=g) (A:=A) idx pts
  have full := run_preserves ha hr
  refine ⟨make_trace hu ha hr (scheduled_order g A idx pts),
    same_feasible ha full, full, ?_⟩
  intro u
  exact ⟨same_feasible ha (trial_preserves ha hr u),trial_preserves ha hr u⟩

theorem first_update (ha : Feasible g A) (idx : Index V K P) (pts : List V) (cap : P → Prop)
    {t u : P} (ht : t ≤ u) :
    let ops := schedule g A idx pts
    First g cap (trial g.h u A ops) t ↔ First g cap (runAll A ops) t :=
  first_same ha (scheduled_ready idx pts) (scheduled_order g A idx pts) cap ht

/-- At the next search, observe an equality-only graft on a positive
block with the same partition, signs, and live endpoints. The operation
reads the current matrix after earlier grafts, not the pre-scan matrix.
δ is the actual step, whereas the clipping parameter below is δ+δ. -/
structure Graft (g : Frame V K P) (B : V → V → F) (ds pts : List V)
    (δ : P) (e : Op V) : Prop where
  bud : e.d ∈ ds
  recv : e.y ∈ pts
  send : e.r ∈ pts
  axis : g.pos e.d = e.row
  aligned : g.pos e.d = g.pos e.y
  opp : g.pos e.d ≠ g.pos e.r
  block : g.block e.d = g.block e.y
  outward : g.block e.r ≠ g.block e.d
  rsend : g.role e.r = .plus
  ysend : g.role e.y = .plus
  down : g.role e.d = .minus
  edge : (g.h e.r - δ) + (g.h e.d + δ) = 0
  target : g.h e.y - δ = g.h e.d + δ
  nz : incoming B e ≠ 0

variable {ds pts : List V} {idx : Index V K P} {δ : P}

omit [DecidableEq V] [DecidableLE P] [DecidableEq K] [DecidableEq F] [DecidableEq P] in
theorem preconditions (he : Graft g B ds pts δ e) (hp : 0 < δ) :
    Ready g B e := by
  have hh := he.target
  have ht := he.edge
  exact ⟨he.block,he.outward,he.rsend,he.ysend,by grind,by grind,he.nz⟩

omit [DecidableEq V] in
theorem lookup_hits (cov : Covers g idx ds pts) (hp : 0 < δ)
    (he : Graft g B ds pts δ e) (hs : Same g A B) :
    e ∈ schedule g A idx pts ∧ Strong g (parent e).1 (parent e).2 ∧
    g.h (parent e).1 + g.h (parent e).2 = δ+δ := by
  have hb : Same g B A := fun i j ho ht => (hs i j ho ht).symm
  have hr := same_ready hb (preconditions he hp)
  have hh := hr.tight
  have ht := he.target
  have heq : g.h e.r = -g.h e.d := by grind
  have hm : idx.bud (g.block e.y) = some e.d := by
    rw [←he.block]
    exact cov.1 e.d he.bud
  have hn : idx.sender (-g.h e.d) = some e.r := by
    rw [←heq]
    exact cov.2 e.r he.send he.rsend
  have hpt : g.block e.r ≠ g.block e.y := by rw [← he.block]; exact he.outward
  refine ⟨listed.mpr ⟨⟨e.y,he.recv,?_⟩,?_⟩,?_⟩
  · simp only [pick,hm, Option.bind_eq_bind,Option.bind,hn,create,he.axis]
    rfl
  · unfold eligible
    exact _root_.decide_eq_true ⟨he.aligned,he.opp,he.block,he.outward,he.rsend,he.ysend,
      he.down,hr.tight,by have := hr.higher; grind,hr.nz⟩
  · have hs1 := he.rsend
    have hs2 := he.ysend
    cases hw : e.row <;>
      simp only [parent,hw,Bool.false_eq_true,↓reduceIte,Strong,Outside] <;> grind

/-- Every step in this list is inspected in its own current matrix. -/
inductive Rediscovery (g : Frame V K P) (ds pts : List V) (δ : P) :
    (V → V → F) → List (Op V) → Prop where
  | nil (B : V → V → F) : Rediscovery g ds pts δ B []
  | cons {B : V → V → F} {f : Op V} {fs : List (Op V)} : Graft g B ds pts δ f →
      Rediscovery g ds pts δ (perform B f) fs → Rediscovery g ds pts δ B (f::fs)

theorem derive_scheduled (hu : Unique g) (ha : Feasible g A)
    (cov : Covers g idx ds pts) (hp : 0 < δ)
    (hs : Rediscovery g ds pts δ (trial g.h (δ+δ) A (schedule g A idx pts)) es) :
    ∀ f ∈ es, f ∈ schedule g A idx pts ∧ Strong g (parent f).1 (parent f).2 ∧
      g.h (parent f).1 + g.h (parent f).2 = δ+δ := by
  obtain ⟨tr,_,_,ht⟩ := admissible hu ha idx pts
  induction es with
  | nil => simp
  | cons f fs ih =>
    cases hs with
    | cons hg tail =>
      obtain ⟨hmem,hw,heq⟩ := lookup_hits cov hp hg (ht (δ+δ)).2
      have hz := trial_clear tr hmem hw (δ+δ) (by grind)
      rw [ParityInner.inert _ f hz] at tail
      intro e he
      rcases List.mem_cons.mp he with heq'|he'
      · subst e; exact ⟨hmem,hw,heq⟩
      · exact ih tail e he'

/-- A surviving positive edge between distinct blocks at the chosen time
cannot vanish solely because of repeated equality grafts in a stable forest.
All feasibility and tight-parent hypotheses are on the initial matrix. -/
theorem progress (hu : Unique g) (ha : Feasible g A)
    (cov : Covers g idx ds pts) (hp : 0 < δ)
    (hs : Rediscovery g ds pts δ (trial g.h (δ+δ) A (schedule g A idx pts)) es)
    (event : ∃ i j, Strong g i j ∧ g.h i + g.h j = δ+δ ∧
      trial g.h (δ+δ) A (schedule g A idx pts) i j ≠ 0)
    (closed : ∀ i j, Strong g i j → g.h i + g.h j = δ+δ →
       runAll (trial g.h (δ+δ) A (schedule g A idx pts)) es i j = 0) : False := by
  have sch := derive_scheduled hu ha cov hp hs
  have tr := (admissible hu ha idx pts).1
  rw [ParityInner.stable tr (δ+δ) es sch] at closed
  obtain ⟨i,j,hw,ht,hne⟩ := event
  exact hne (closed i j hw ht)

/-- Full local step, including mixed events, checked from the old price
representation. A cap may tie an edge. At any non-cap first event, the next
closed search is forced to leave the stable-forest case. -/
theorem local_step {L : Type} (p : Paths g L) (ha : Feasible g A) (hc : Closed g A)
    (hb : ∀ d ∈ ds, ∀ f ∈ ds, g.block d = g.block f → d = f)
    (hp : 0 < δ) {cap : P → Prop}
    (hf : First g cap (runAll A (schedule g A (byList g ds pts) pts)) (δ+δ)) :
    let ops := schedule g A (byList g ds pts) pts
    let C := trial g.h (δ+δ) A ops
    Trace g.h (Strong g) A ops ∧
    First g cap C (δ+δ) ∧
    Feasible (advance g δ) C ∧
    (∀ gs, Rediscovery g ds pts δ C gs →
       Closed (advance g δ) (runAll C gs) → cap (δ+δ)) := by
  have hu := unique_from_paths p
  have cov := covered hu ds pts hb
  let idx := byList g ds pts
  obtain ⟨ht,_,_,hall⟩ := admissible hu ha idx pts
  obtain ⟨hfeas,hsame⟩ := hall (δ+δ)
  have hfirst := (first_update ha idx pts cap (show δ+δ ≤ δ+δ by grind)).mpr hf
  refine ⟨ht,hfirst,update_feasible hfeas (closed_same hc hsame) hp hfirst,?_⟩
  intro gs hgs hclosed
  have sch := derive_scheduled hu ha cov hp hgs
  have eq := ParityInner.stable ht (δ+δ) gs sch
  rw [eq] at hclosed
  exact Classical.byContradiction (fun hn => update_opens hfirst.1 hn hclosed)

end Compile

#print axioms matching_support
#print axioms same_terminal
#print axioms unique_from_paths
#print axioms same_feasible
#print axioms same_ready
#print axioms donor
#print axioms delay
#print axioms stable_step
#print axioms sender_tie
#print axioms legal_step
#print axioms ready_tail
#print axioms make_trace
#print axioms run_preserves
#print axioms weak_earlier
#print axioms weak_clip
#print axioms trial_preserves
#print axioms visible
#print axioms fires_same
#print axioms first_same
#print axioms closed_same
#print axioms retreat
#print axioms converging_time
#print axioms update_feasible
#print axioms update_opens
#print axioms find_unique
#print axioms covered
#print axioms slots
#print axioms listed
#print axioms scheduled_ready
#print axioms scheduled_order
#print axioms admissible
#print axioms first_update
#print axioms preconditions
#print axioms lookup_hits
#print axioms derive_scheduled
#print axioms progress
#print axioms local_step
end ParityGuard
