import ParityProgressEdit
import ParityAugment
import ParityShieldPrice

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Starting from a unique tight matching, track the same vertex through
arbitrary local matrix edits. Every positive dual step in the resulting
history assigns that vertex the plus role. -/
namespace ParityProgressRun
open Lean.Grind ParityLayout ParityBridge ParityBud ParityOptimal ParityShieldTerm
  ParityDefect ParityProgressShape ParityProgressSlope ParityProgressWitness
  ParityRank ParityConverse ParityProjection ParityGuard ParityProgressEdit
  ParityBR ParityTight
variable {V K F P : Type} {G : Pairs V} {B : List V} {f : V → Bool} {v : V}
  {S : K → V → Bool} {q q' : K → P} {cs ds us zs : List K} {a a' : V → P}
  {t : K → V × V} [Field F] [IntModule P] {δ : P} {xs ys : List V}
  {b c : Board V K F P} {M N : V → V → F} {k : K} {R : List V}

def source (b : Board V K F P) (k : K) := {b with cs := k::b.cs}

theorem zero (z : b.q k = 0) : Live S t R v (source b k) ↔ Live S t R v b := by
  have eq := free_zero S b.a b.cs (b.xs++b.ys) z
  exact ⟨fun h => ⟨h.order,h.rows,h.cols,h.square,h.det,eq.symm.trans h.bal⟩,
    fun h => ⟨h.order,h.rows,h.cols,h.square,h.det,eq.trans h.bal⟩⟩

variable [DecidableEq V]
theorem trim (h : Live S t R v b) (same : ∀ i ∈ b.xs, ∀ j ∈ b.ys, N i j = b.M i j) :
    Live S t R v {b with M := N} := by
  exact ⟨h.order,h.rows,h.cols,h.square,free_minor N _ _ h.rows h.cols h.square
    (ParityShieldDet.restrict (minor_free _ _ _ h.det) same),h.bal⟩

structure Segment (G : Pairs V) (B : List V) (f : V → Bool) : Prop where
  lines : ∀ e ∈ G, one f e = true → single B e = true
  sub : ∀ e ∈ G, f e.1 = true → f e.2 = true → single B e = false
  singleEnd : (G.filter (one f)).length = 1

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem begin_path {g : Graph V} {sup : V → V → Prop} (d : Dual g sup K P)
    (layout : (v::(xs++ys)).Perm (R ++ ends (ds.map t)))
    (e : ParityAugment.Realizes sup M xs ys) (nd : (xs++ys).Nodup)
    (u : Unique g (fun i => i ∈ xs++ys)) :
    Live d.S t R v (⟨xs,ys,ds,d.cs,M,d.h,d.q⟩ : Board V K F P) := by
  obtain ⟨m,mat,ordinary⟩ := ParityAugment.forced d e nd u
  obtain ⟨size,nz⟩ := ParityNonzero.regular nd ordinary
  have eq := ParityShieldPrice.graph d nd mat
  refine ⟨layout,(List.nodup_append.mp nd).1,(List.nodup_append.mp nd).2.1,size,nz,?_⟩
  change gap d.S d.cs d.h d.q (xs++ys) = 0
  rw [gap,eq]
  grind

def safe (S : K → V → Bool) (b : Board V K F P) :=
  (∀ k ∈ b.cs, 0 ≤ b.q k) ∧
  (∀ i j, b.M i j ≠ 0 → sep S b.q b.cs i j ≤ b.a i + b.a j)

/-- The only input about the velocity of v is that it follows the indicated role. -/
structure Shift (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V) (v : V)
    (b : Board V K F P) (us zs : List K) (a' : V → P) (q' : K → P) (δ : P) (r : Role)
    : Prop where
  listing : b.cs = b.ds++us++zs
  step : 0 < δ
  z : Motion G B S b.ds us zs t b.a a' b.q q' δ
  valid : safe S {b with a := a', q := q'}
  speed : height S b.cs a' q' v = move r (height S b.cs b.a b.q v) δ

theorem shift {r : Role} (shape : Segment G B f)
    (h : Live S t ((ends G).filter f) v b) (d : Shift G B S t v b us zs a' q' δ r) :
    Live S t ((ends G).filter f) v {b with a := a', q := q'} ∧ r = .plus := by
  have speed : height S b.cs b.a b.q v - δ ≤ height S b.cs a' q' v := by
    rw [d.speed]
    have pos := d.step
    cases r <;> simp only [move] <;> grind
  have path : Path G B b.ds t f v b.xs b.ys :=
    ⟨shape.lines,shape.sub,shape.singleEnd,h.order⟩
  obtain ⟨nn,df⟩ := d.valid
  change ∀ k ∈ b.cs, 0 ≤ q' k at nn
  change ∀ i j, b.M i j ≠ 0 → sep S q' b.cs i j ≤ a' i + a' j at df
  have bal := h.bal
  rw [d.listing] at speed nn df bal
  have pos := d.step
  obtain ⟨eq,eq'⟩ := persist path d.z (by grind) h.det bal speed nn df
  rw [← d.listing,d.speed] at eq
  rw [← d.listing] at eq'
  refine ⟨⟨h.order,h.rows,h.cols,h.square,h.det,eq'⟩,?_⟩
  cases r <;> simp only [move] at eq <;> grind

/-- Local event relation. No constructor assumes the determinant or the price
identity for an output witness, or the sign of v after a dual update. -/
inductive Event (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V) (v : V) :
    Board V K F P → Board V K F P → Option Role → Prop where
  | reorder {b : Board V K F P} {xs ys : List V} {ds cs : List K}
      (p : b.xs.Perm xs) (r : b.ys.Perm ys) (d : b.ds.Perm ds) (w : b.cs.Perm cs) :
      Event G B S t v b {b with xs := xs, ys := ys, ds := ds, cs := cs} none
  | restrict {b : Board V K F P} {N : V → V → F}
      (same : ∀ i ∈ b.xs, ∀ j ∈ b.ys, N i j = b.M i j) :
      Event G B S t v b {b with M := N} none
  | makeSource {b : Board V K F P} {k : K} (free : b.q k = 0) :
      Event G B S t v b (source b k) none
  | retireSource {b : Board V K F P} {k : K} (free : b.q k = 0) :
      Event G B S t v (source b k) b none
  | makeNormal {b : Board V K F P} {k : K} {N : V → V → F} (p : Pivot S t b k N) :
      Event G B S t v b (bordered t b k N) none
  | retireNormal {b : Board V K F P} {k : K} {N : V → V → F} (p : Pivot S t b k N) :
      Event G B S t v (bordered t b k N) b none
  | shear {b : Board V K F P} (r d : V) (mask : V → Bool) (row : Bool)
      (off : mask d = false) (donor : if row then d ∈ b.xs else d ∈ b.ys) :
      Event G B S t v b {b with M := if row then turn (repair (turn b.M) r d mask)
                                      else repair b.M r d mask} none
  | strict {b : Board V K F P} {N : V → V → F} (good : safe S b)
      (after : safe S {b with M := N})
      (same : ∀ i j, sep S b.q b.cs i j = b.a i + b.a j → N i j = b.M i j) :
      Event G B S t v b {b with M := N} none
  | dual {b : Board V K F P} {us zs : List K} {a' : V → P} {q' : K → P} {δ : P} {r : Role}
      (d : Shift G B S t v b us zs a' q' δ r) :
      Event G B S t v b {b with a := a', q := q'} (some r)

theorem step {e : Option Role} (shape : Segment G B f)
    (h : Live S t ((ends G).filter f) v b) (d : Event G B S t v b c e) :
    Live S t ((ends G).filter f) v c ∧ ∀ r, e = some r → r = .plus := by
  cases d with
  | reorder p r d w => exact ⟨order h p r d w,by simp⟩
  | restrict same => exact ⟨trim h same,by simp⟩
  | makeSource free => exact ⟨(zero free).mpr h,by simp⟩
  | retireSource free => exact ⟨(zero free).mp h,by simp⟩
  | makeNormal p => exact ⟨(pivot p).mpr h,by simp⟩
  | retireNormal p => exact ⟨(pivot p).mp h,by simp⟩
  | shear r d mask row off donor => exact ⟨graft h r d mask row off donor,by simp⟩
  | strict good after same =>
    exact ⟨⟨h.order,h.rows,h.cols,h.square,
      preserves h.det h.bal good.1 good.2 after.2 same,h.bal⟩,by simp⟩
  | dual d =>
    obtain ⟨l,p⟩ := shift shape h d
    exact ⟨l,by simp [p]⟩

inductive History (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V) (v : V) :
    Board V K F P → Board V K F P → List (Option Role) → Prop where
  | empty (b : Board V K F P) : History G B S t v b b []
  | next {b c d : Board V K F P} {e : Option Role} {es : List (Option Role)}
      (a : Event G B S t v b c e) (rest : History G B S t v c d es) :
      History G B S t v b d (e::es)

theorem trace {es : List (Option Role)} (shape : Segment G B f)
    (h : Live S t ((ends G).filter f) v b) (d : History G B S t v b c es) :
    Live S t ((ends G).filter f) v c ∧ ∀ r, some r ∈ es → r = .plus := by
  induction d with
  | empty => exact ⟨h,by simp⟩
  | next a _ ih =>
    obtain ⟨l,p⟩ := step shape h a
    obtain ⟨result,sign⟩ := ih l
    refine ⟨result,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · exact p _ e.symm
    · exact sign _ e

theorem monotone {g : Graph V} {sup : V → V → Prop} {es : List (Option Role)}
    (d : Dual g sup K P) (shape : Segment G B f)
    (layout : (v::(xs++ys)).Perm ((ends G).filter f ++ ends (ds.map t)))
    (e : ParityAugment.Realizes sup M xs ys) (nd : (xs++ys).Nodup)
    (u : Unique g (fun i => i ∈ xs++ys))
    (hist : History G B d.S t v ⟨xs,ys,ds,d.cs,M,d.h,d.q⟩ c es) :
    minor c.M c.xs c.ys ≠ 0 ∧ gap d.S c.cs c.a c.q (c.xs++c.ys) = 0 ∧
      ∀ r, some r ∈ es → r = .plus := by
  have ⟨live,sign⟩ := trace shape (begin_path d layout e nd u) hist
  exact ⟨live.det,live.bal,sign⟩

#print axioms zero
#print axioms trim
#print axioms begin_path
#print axioms shift
#print axioms step
#print axioms trace
#print axioms monotone
end ParityProgressRun
