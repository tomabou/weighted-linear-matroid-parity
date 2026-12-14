import ParityLocalCut
import ParityGuard

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Open prefix correction + actual minimum scan + replay through ties.
The scan below is a dense reference implementation, not the fast range
index. Correctness and the count of scheduled debits are independent of
how the minimum in an open price interval is implemented.
-/
namespace ParityLocal
open Lean.Grind ParityProjection ParityGuard ParityLocalCut
variable {P K V F : Type} [DecidableEq V] [Field F]
  [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableLE P]
  {g : Frame V K P} {A : V → V → F} {es : List (Op V)}

def before (h : V → P) (q : Option P) (D : V → V → F) : List (Op V) → V → V → F
  | [] => D
  | e::ops => if inside q (atTime h e) then before h q (perform D e) ops else D

theorem strict_clip (ha : Feasible g A) (hr : ∀ f ∈ es, Ready g A f)
    (hs : Ordered g es) (q : Option P) {i j : V} (ho : Outside g i j)
    (hi : inside q (g.h i + g.h j)) :
    before g.h q A es i j = runAll A es i j := by
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb,ht⟩ := ready_tail ha hr
    rw [before]
    split
    · exact ih hb ht tail
    · rename_i late
      apply Eq.symm
      apply weak_earlier ha hr ho
      intro f hf
      cases q with
      | none => simp [inside] at late
      | some s =>
        simp [inside] at late hi
        rcases List.mem_cons.mp hf with he | hm
        · grind
        · have := head f hm; grind

theorem strict_fires (ha : Feasible g A) (hr : ∀ f ∈ es, Ready g A f)
    (hs : Ordered g es) (q : Option P) (cap : P → Prop) {t : P} (hi : inside q t) :
    Fires g cap (before g.h q A es) t ↔ Fires g cap (runAll A es) t := by
  have eq (i j : V) (hc : Candidate g i j) (ht : deadline g i j = t) :
      before g.h q A es i j = runAll A es i j := by
    apply strict_clip ha hr hs q hc.1
    have := visible hc
    cases q <;> simp [inside] at hi ⊢ <;> grind
  constructor
  · rintro (hcap | ⟨x,y,hc,ht,hne⟩)
    · exact Or.inl hcap
    · exact Or.inr ⟨x,y,hc,ht,by rwa [← eq x y hc ht]⟩
  · rintro (hcap | ⟨x,y,hc,ht,hne⟩)
    · exact Or.inl hcap
    · exact Or.inr ⟨x,y,hc,ht,by rwa [eq x y hc ht]⟩

variable [DecidableEq K] [DecidableEq F]

def active (b : Frame V K P) (D : V → V → F) (e : V × V) :=
  decide (b.block e.1 ≠ b.block e.2 ∧ ¬ b.h e.1 + b.h e.2 ≤ 0 ∧
     ((b.role e.1 = .plus ∧ b.role e.2 = .plus) ∨
      (b.role e.1 = .plus ∧ b.role e.2 = .idle) ∨
      (b.role e.1 = .idle ∧ b.role e.2 = .plus)) ∧ D e.1 e.2 ≠ 0)

def pairs (vs : List V) := vs.flatMap (fun i => vs.map (fun j => (i,j)))

omit [DecidableEq V] in
theorem mem_pairs {e : V × V} {vs : List V} :
    e ∈ pairs vs ↔ e.1 ∈ vs ∧ e.2 ∈ vs := by
  cases e
  simp [pairs]

def events (b : Frame V K P) (D : V → V → F) (vs : List V) (caps : List P) :=
  caps ++ (((pairs vs).filter (active b D)).map (fun e => deadline b e.1 e.2))

omit [DecidableEq V] [OrderedAdd P] in
theorem events_spec {vs : List V} (all : ∀ i, i ∈ vs) (caps : List P) (t : P) :
    t ∈ events g A vs caps ↔ Fires g (· ∈ caps) A t := by
  simp only [events,List.mem_append,List.mem_map,List.mem_filter,mem_pairs,active,
    decide_eq_true_eq,Fires,Candidate,Outside,Converging]
  constructor
  · rintro (h|⟨⟨x,y⟩,⟨_,ho,hp,hs,hn⟩,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x,y,⟨ho,by grind,hs⟩,he,hn⟩
  · rintro (h|⟨x,y,⟨ho,hp,hs⟩,he,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x,y),⟨⟨all x,all y⟩,ho,by grind,hs,hn⟩,he⟩

def probe (b : Frame V K P) (D : V → V → F) (vs : List V) (caps : List P)
    (ops : List (Op V)) (q : Option P) :=
  earliest ((events b (before b.h q D ops) vs caps).filter (inside q))

theorem sound {vs : List V} (all : ∀ i, i ∈ vs) (caps : List P)
    (ha : Feasible g A) (hr : ∀ f ∈ es, Ready g A f) (hs : Ordered g es) :
    Sound (Fires g (· ∈ caps) (runAll A es)) (probe g A vs caps es) := by
  intro q
  have eq (t : P) :
      t ∈ (events g (before g.h q A es) vs caps).filter (inside q) ↔
      inside q t ∧ Fires g (· ∈ caps) (runAll A es) t := by
    rw [List.mem_filter,events_spec all]
    constructor
    · exact fun ⟨hf,hi⟩ => ⟨hi,(strict_fires ha hr hs q _ hi).mp hf⟩
    · exact fun ⟨hi,hf⟩ => ⟨(strict_fires ha hr hs q _ hi).mpr hf,hi⟩
  have h := earliest_best ((events g (before g.h q A es) vs caps).filter (inside q))
  exact ⟨fun x hx => (eq x).mp (h.1 x hx),fun y hy => h.2 y ((eq y).mpr hy)⟩

/-- If a finite cap lies strictly inside the tested range, a closed
trial at that cap suffices. An exact tie with q stays on the open side. -/
def clipped (b : Frame V K P) (D : V → V → F) (vs : List V) (caps : List P)
    (ops : List (Op V)) (q : Option P) :=
  match earliest caps with
  | none => probe b D vs caps ops q
  | some c =>
    if inside q c then earliest (events b (trial b.h c D ops) vs caps)
    else probe b D vs caps ops q

theorem clipped_sound {vs : List V} (all : ∀ i, i ∈ vs) (caps : List P)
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
      obtain ⟨x,hx,le⟩ := h.2 c ((events_spec all _ _).mpr (Or.inl mem))
      have hxf := (events_spec all _ _).mp (h.1 x hx)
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
          obtain ⟨z,hz,hzy⟩ := h.2 y ((events_spec all _ _).mpr hf')
          rw [hx] at hz
          exact (Option.some.inj hz).symm ▸ hzy
        · grind
    · exact op

variable [DecidableEq P]

def actual (b : Frame V K P) (D : V → V → F) (ds pts vs : List V)
    (caps : List P) (xs : Debits P) :=
  scan xs (clipped b D vs caps (schedule b D (byList b ds pts) pts))

theorem correct {vs : List V} (all : ∀ i, i ∈ vs) (ds pts : List V)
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

def receipt {vs : List V} (all : ∀ i, i ∈ vs) (ds pts : List V)
    (caps : List P) (xs : Debits P) (ha : Feasible g A) : ParityInvoiceCore.Run :=
  let r := actual g A ds pts vs caps xs
  ⟨due xs r.1,r.2,(correct all ds pts caps xs ha).2.1⟩

theorem commit {vs ds pts : List V} (all : ∀ i, i ∈ vs) (caps : List P) (xs : Debits P)
    {L : Type} (p : Paths g L) (ha : Feasible g A) (hc : Closed g A)
    (hb : ∀ d ∈ ds, ∀ f ∈ ds, g.block d = g.block f → d = f)
    (pos : ∀ c ∈ caps, 0 < c) {δ : P} (out : (actual g A ds pts vs caps xs).1 = some (δ+δ)) :
    let ops := schedule g A (byList g ds pts) pts
    let C := trial g.h (δ+δ) A ops
    Trace g.h (Strong g) A ops ∧ First g (· ∈ caps) C (δ+δ) ∧
    Feasible (advance g δ) C ∧
    (∀ gs, Rediscovery g ds pts δ C gs →
       Closed (advance g δ) (runAll C gs) → δ+δ ∈ caps) := by
  have h := (correct all ds pts caps xs ha).1
  have hp : 0 < δ := by
    rcases h.1 _ out with hit|⟨i,j,hc',eq,_⟩
    · have := pos _ hit
      grind
    · have := visible hc'
      have := hc'.2.1
      grind
  apply local_step p ha hc hb hp
  refine ⟨h.1 _ out,?_⟩
  intro s hs
  obtain ⟨x,he,hl⟩ := h.2 s hs
  rw [out] at he
  exact (Option.some.inj he).symm ▸ hl

#print axioms strict_clip
#print axioms strict_fires
#print axioms mem_pairs
#print axioms events_spec
#print axioms sound
#print axioms clipped_sound
#print axioms correct
#print axioms commit
end ParityLocal
