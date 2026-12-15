import ParityLocalMeter

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Active support is enough. This applies even for total matrices
on Nat. The carrier cannot in general be listed in a finite array. -/
namespace ParityFinite
open Lean.Grind ParityProjection ParityGuard ParityLocalCut ParityLocal
  ParityLocalSelect ParityLocalLane ParityLocalMeter ParityLocalPivot
variable {P K V F : Type} [DecidableEq V] [Field F]
  [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableLE P]
  {g : Frame V K P} {A : V → V → F} {es : List (Op V)} {vs : List V}

def Support (vs : List V) (A : V → V → F) := ∀ i j, A i j ≠ 0 → i ∈ vs ∧ j ∈ vs

omit [DecidableEq V] in
theorem transpose (all : Support vs A) : Support vs (turn A) :=
  fun i j h => (all j i h).symm

theorem update (all : Support vs A) (e : Op V) : Support vs (col A e) := by
  intro i j h
  by_cases hz : A i j = 0
  · unfold col at h
    split at h
    · rename_i eq
      subst j
      have a : A e.r e.y ≠ 0 := by intro z; rw [Field.div_eq_mul_inv,z] at h; grind
      have b : A i e.d ≠ 0 := by intro z; rw [z] at h; grind
      exact ⟨(all _ _ b).1,(all _ _ a).2⟩
    · contradiction
  exact all _ _ hz

theorem one (all : Support vs A) (e : Op V) : Support vs (perform A e) := by
  unfold perform
  split
  · exact transpose (update (transpose all) e)
  · exact update all e

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem open_support (all : Support vs A) (h : V → P) (q : Option P) (es : List (Op V)) :
    Support vs (before h q A es) := by
  induction es generalizing A with
  | nil => exact all
  | cons e es ih =>
    rw [before]
    split
    · exact ih (one all e)
    · exact all

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem trial_support (all : Support vs A) (h : V → P) (q : P) (es : List (Op V)) :
    Support vs (trial h q A es) := by
  induction es generalizing A with
  | nil => exact all
  | cons e es ih =>
    rw [trial]
    split
    · exact ih (one all e)
    · exact all

variable [DecidableEq K] [DecidableEq F]
omit [DecidableEq V] [OrderedAdd P] in
theorem events_spec {vs : List V} (all : Support vs A) (caps : List P) (t : P) :
    t ∈ events g A vs caps ↔ Fires g (· ∈ caps) A t := by
  simp only [events,List.mem_append,List.mem_map,List.mem_filter,mem_pairs,active,
    decide_eq_true_eq,Fires,Candidate,Outside,Converging]
  constructor
  · rintro (h|⟨⟨x,y⟩,⟨_,ho,hp,hs,hn⟩,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x,y,⟨ho,by grind,hs⟩,he,hn⟩
  · rintro (h|⟨x,y,⟨ho,hp,hs⟩,he,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x,y),⟨⟨(all x y hn).1,(all x y hn).2⟩,ho,by grind,hs,hn⟩,he⟩

theorem sound {vs : List V} (all : Support vs A) (caps : List P)
    (ha : Feasible g A) (hr : ∀ f ∈ es, Ready g A f) (hs : Ordered g es) :
    Sound (Fires g (· ∈ caps) (runAll A es)) (probe g A vs caps es) := by
  intro q
  have eq (t : P) :
      t ∈ (events g (before g.h q A es) vs caps).filter (inside q) ↔
      inside q t ∧ Fires g (· ∈ caps) (runAll A es) t := by
    rw [List.mem_filter,events_spec (open_support all _ _ _)]
    constructor
    · exact fun ⟨hf,hi⟩ => ⟨hi,(strict_fires ha hr hs q _ hi).mp hf⟩
    · exact fun ⟨hi,hf⟩ => ⟨(strict_fires ha hr hs q _ hi).mpr hf,hi⟩
  have h := earliest_best ((events g (before g.h q A es) vs caps).filter (inside q))
  exact ⟨fun x hx => (eq x).mp (h.1 x hx),fun y hy => h.2 y ((eq y).mpr hy)⟩

theorem clipped_sound {vs : List V} (all : Support vs A) (caps : List P)
    (ha : Feasible g A) (hr : ∀ f ∈ es, Ready g A f) (hs : Ordered g es) :
    Sound (Fires g (· ∈ caps) (runAll A es)) (clipped g A vs caps es) := by
  intro q
  have op := sound all caps ha hr hs q
  rw [clipped]
  split
  · exact op
  · rename_i c he
    split
    · rename_i hc
      let D := trial g.h c A es
      have mem : c ∈ caps := (earliest_best caps).1 c he
      have h := earliest_best (events g D vs caps)
      obtain ⟨x,hx,le⟩ := h.2 c ((events_spec (trial_support all g.h c es) _ _).mpr (Or.inl mem))
      have hxf := (events_spec (trial_support all g.h c es) _ _).mp (h.1 x hx)
      have hf := (fires_same ha hr hs _ le).mp hxf
      rw [hx]
      refine ⟨?_,?_⟩
      · intro u hu
        have e := Option.some.inj hu
        subst u
        exact ⟨by cases q <;> simp [inside] at hc ⊢ <;> grind,hf⟩
      · intro y hy
        refine ⟨x,rfl,?_⟩
        by_cases hle : y ≤ c
        · have hf' := (fires_same ha hr hs _ hle).mpr hy.2
          obtain ⟨z,hz,hzy⟩ := h.2 y ((events_spec (trial_support all g.h c es) _ _).mpr hf')
          rw [hx] at hz
          exact (Option.some.inj hz).symm ▸ hzy
        · grind
    · exact op

variable [DecidableEq P]
theorem correct {vs : List V} (all : Support vs A) (ds pts : List V)
    (caps : List P) (xs : Debits P) (ha : Feasible g A) :
    let ops := schedule g A (byList g ds pts) pts
    let r := actual g A ds pts vs caps xs
    Best (Fires g (· ∈ caps) (runAll A ops)) r.1 ∧
    ParityInvoiceCore.Doubles (due xs r.1) 1 r.2 ∧
    r.2.sum ≤ 1+4*due xs r.1 ∧ 2^r.2.length ≤ max 2 (4*due xs r.1) := by
  intro ops r
  let p := clipped g A vs caps ops
  have ok : Sound (Fires g (· ∈ caps) (runAll A ops)) p :=
    clipped_sound all caps ha (scheduled_ready _ _) (scheduled_order _ _ _ _)
  have hm : Best (Fires g (· ∈ caps) (runAll A ops)) (p none) := by
    simpa only [inside,true_and] using ok none
  have a : r.1 = p none ∧ ParityInvoiceCore.Doubles (due xs (p none)) 1 r.2 :=
    scan_spec xs hm ok
  have h := billed xs hm ok
  rw [a.1]
  exact ⟨hm,a.2,h.2⟩

theorem charged (all : Support vs A) (ds pts : List V) (caps : List P)
    (fee : Op V → Nat) {other : Lanes P} (ho : ordered other) (ha : Feasible g A) :
    let d := build g A vs ds pts caps fee other
    let r := measured d
    let paid := due (rows d).flatten r.1
    Best (Fires g (· ∈ caps) (runAll A d.ops)) r.1 ∧
    ParityInvoiceCore.Doubles paid 1 (r.2.map (bill fee)) ∧
    (r.2.map (bill fee)).sum ≤ 1+4*paid ∧ 2^r.2.length ≤ max 2 (4*paid) ∧
    Short (positions (rows d)) r.2 := by
  intro d r _
  obtain ⟨e,sh⟩ := exact_eval g A vs ds pts caps fee ho
  have h := correct all ds pts caps (rows d).flatten ha
  rw [← e] at h
  simp only [List.length_map] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,sh⟩

theorem unbounded (vs : List Nat) : ¬ (∀ i, i ∈ vs) := by
  intro h
  have b : ∀ x ∈ vs, x ≤ vs.sum := by
    clear h
    induction vs with
    | nil => simp
    | cons i is ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl|m
      · omega
      · have := ih x m; omega
  have := b _ (h (vs.sum+1))
  omega

#print axioms transpose
#print axioms update
#print axioms one
#print axioms open_support
#print axioms trial_support
#print axioms events_spec
#print axioms sound
#print axioms clipped_sound
#print axioms correct
#print axioms charged
#print axioms unbounded
end ParityFinite
