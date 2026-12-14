import ParityProgressStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Strict support preservation on every interleaving of projected rows and columns. -/
namespace ParityClip
open Lean.Grind ParityLayout ParityBridge ParityBud ParityProjection ParityGuard
  ParityDefect ParityProgressSlope ParityProgressWitness ParityShieldPort
  ParityProgressRun ParityProgressEdit ParityProgressNext ParityInsertFlow ParityProgressStep
variable {V K F P R J : Type} {G U : Pairs V} {B N : List V}
  {S : K → V → Bool} {q : K → P} {cs ds us zs : List K} {a : V → P}
  {t : K → V × V} [Field F] [IntModule P] {δ : P} {xs ys : List V}
  {M M' L : V → V → F} {k : K} {A : R → V → F} {rs : List R} {g : Frame V J P}
  {caps : List P} {ρ : V → Role} {buds pts : List V}
  [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V]
  {r : Ray G B S t ds us zs g a q caps ρ M} {i j d y : V}

/-- All checks concern the initial panel. For a maximal positive unit
the bud is outside every cut, internal vertex prices are stationary and
only a common cut may move among cuts meeting the interior. -/
structure Geometry (r : Ray G B S t ds us zs g a q caps ρ M)
    (buds pts xs ys : List V) : Prop where
  support : ∀ i j, M i j ≠ 0 → i ∈ xs ∧ j ∈ ys ∧ g.pos i = true ∧ g.pos j = false
  apart : ∀ i j, M i j ≠ 0 → Outside g i j →
    ∀ k ∈ ds++us++zs, S k i = true → S k j = false
  axis : ∀ d ∈ buds, if g.pos d then d ∈ dr (ds.map t) else d ∈ dc (ds.map t)
  bare : ∀ d ∈ buds, ∀ k ∈ ds++us++zs, S k d = false
  live : ∀ y ∈ pts, g.role y = .plus → if g.pos y then y ∈ xs else y ∈ ys
  visible : ∀ y ∈ pts, g.role y = .plus → ρ y = .plus
  vertex : ∀ δ, 0 < δ → ∀ d ∈ buds, ∀ i, g.block i = g.block d → i ≠ d →
    r.vert δ i = a i
  freeze : ∀ δ, 0 < δ → ∀ d ∈ buds, ∀ i j, g.block i = g.block d →
    g.block j = g.block d → i ≠ d → j ≠ d →
    ∀ k ∈ ds++us++zs, S k i ≠ S k j → r.cut δ k = q k

/-- The invariant can be read in either orientation. -/
structure Entry (r : Ray G B S t ds us zs g a q caps ρ M) (i j : V) : Prop where
  df : sep S q (ds++us++zs) i j ≤ a i + a j
  contact : Outside g i j → ρ i = g.role i ∧ ρ j = g.role j
  internal : ∀ δ, 0 < δ → ¬Outside g i j →
    r.vert δ i + r.vert δ j - sep S (r.cut δ) (ds++us++zs) i j =
      a i + a j - sep S q (ds++us++zs) i j

theorem transpose (h : Entry r i j) : Entry r j i := by
  constructor
  · rw [ParityTight.sep_symm]
    have := h.df
    grind
  · intro o
    exact (h.contact (Ne.symm o)).symm
  · intro δ hp inside
    rw [ParityTight.sep_symm _ _ _ j i,ParityTight.sep_symm _ q _ j i]
    have := h.internal _ hp (fun e => inside (Ne.symm e))
    grind

def Holds (r : Ray G B S t ds us zs g a q caps ρ M) (xs ys : List V)
    (C : V → V → F) : Prop :=
  ∀ i j, C i j ≠ 0 → i ∈ xs ∧ j ∈ ys ∧ g.pos i = true ∧ g.pos j = false ∧ Entry r i j

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem base (shape : Geometry r buds pts xs ys)
    (df : ∀ i j, M i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j) :
    Holds r xs ys M := by
  intro i j nz
  obtain ⟨x,y,p,q⟩ := shape.support _ _ nz
  exact ⟨x,y,p,q,df _ _ nz,r.contact _ _ nz,fun δ h => r.internal δ h _ _ nz⟩

theorem feasible (shape : Geometry r buds pts xs ys)
    (initial : g.h = height S (ds++us++zs) a q)
    (df : ∀ i j, M i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j) :
    ParityGuard.Feasible g M := by
  intro i j out nz
  have h := df _ _ nz
  rw [ParityProgressNext.separate (shape.apart _ _ nz out)] at h
  rw [initial]
  unfold height
  grind

omit [Field F] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableEq V] in
theorem frozen {q' : K → P} (h : ∀ k ∈ cs, S k i ≠ S k j → q' k = q k) :
    sep S q' cs i j = sep S q cs i j := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [sep,sep,ih (fun _ hk => h _ (List.mem_cons_of_mem _ hk))]
    split
    · rfl
    · rw [h _ List.mem_cons_self (by assumption)]

/-- The bud has no common cut with the partner of any donor.
Strict increase in height therefore gives strict slack even for
a write inside the recipient unit. -/
theorem strict (shape : Geometry r buds pts xs ys)
    (initial : g.h = height S (ds++us++zs) a q)
    (hd : d ∈ buds) (hy : y ∈ pts) (plus : g.role y = .plus)
    (higher : g.h d < g.h y) (block : g.block d = g.block y)
    (don : Entry r i d) (ne : i ≠ d) :
    Entry r i y ∧ sep S q (ds++us++zs) i y < a i + a y := by
  have sepD := ParityProgressNext.separate (i:=i) (q:=q)
    (fun k hk _ => shape.bare d hd k hk)
  have a0 := don.df
  have b0 := sep_le S i y r.nonneg
  have pos : sep S q (ds++us++zs) i y < a i + a y := by
    rw [initial] at higher
    unfold height at higher
    grind
  refine ⟨⟨by grind,?_,?_⟩,pos⟩
  · intro o
    have e := don.contact (by unfold Outside at *; grind)
    exact ⟨e.1,(shape.visible y hy plus).trans plus.symm⟩
  · intro δ hp inside
    have b : g.block i = g.block d := by unfold Outside at inside; grind
    have yn : y ≠ d := by grind
    rw [shape.vertex _ hp d hd i b ne,shape.vertex _ hp d hd y block.symm yn,
        frozen (shape.freeze _ hp d hd i y b block.symm ne yn)]

variable {e : Op V} {es : List (Op V)} {C D : V → V → F}

structure Plan (g : Frame V J P) (buds pts : List V) (e : Op V) : Prop where
  bud : e.d ∈ buds
  recv : e.y ∈ pts
  axis : g.pos e.d = e.row
  same : g.pos e.d = g.pos e.y
  plus : g.role e.y = .plus
  block : g.block e.d = g.block e.y
  higher : g.h e.d < g.h e.y

variable [DecidableLE P] [DecidableEq J] [DecidableEq F] [DecidableEq P] in
omit [DecidableEq V] [OrderedAdd P] in
theorem plan (he : e ∈ ops g M buds pts) : Plan g buds pts e := by
  obtain ⟨⟨y,hy,hit⟩,ok⟩ := listed.mp he
  have ready := scheduled_ready (g:=g) (A:=M) _ _ e he
  unfold eligible at ok
  obtain ⟨same,_,_⟩ := _root_.of_decide_eq_true ok
  simp only [ParityGuard.pick,byList,Option.bind_eq_bind] at hit
  cases hd : buds.find? (fun d => decide (g.block d = g.block y)) with
  | none => simp [hd] at hit
  | some d =>
    simp only [hd,Option.bind] at hit
    split at hit
    · contradiction
    · have hit' := Option.some.inj hit
      subst e
      exact ⟨List.mem_of_find?_eq_some hd,hy,rfl,same,ready.ysend,ready.block,ready.higher⟩

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem typed (shape : Geometry r buds pts xs ys) (he : Plan g buds pts e)
    (ne : e.y ≠ e.d) : Typed (dr (ds.map t)) (dc (ds.map t)) e := by
  exact ⟨ne,by rw [←he.axis]; exact shape.axis _ he.bud⟩

structure Preserved (r : Ray G B S t ds us zs g a q caps ρ M)
    (xs ys : List V) (C D : V → V → F) : Prop where
  holds : Holds r xs ys D
  tight : ∀ i j, sep S q (ds++us++zs) i j = a i + a j → D i j = C i j

theorem one (shape : Geometry r buds pts xs ys)
    (initial : g.h = height S (ds++us++zs) a q)
    (hc : Holds r xs ys C) (he : Plan g buds pts e) :
    Preserved r xs ys C (perform C e) := by
  have axis := he.axis
  have side := he.same
  have loc := shape.live _ he.recv he.plus
  have changed : ∀ i j, perform C e i j ≠ C i j →
      (i ∈ xs ∧ j ∈ ys ∧ g.pos i = true ∧ g.pos j = false ∧ Entry r i j) ∧
      sep S q (ds++us++zs) i j < a i + a j := by
    intro i j change
    cases b : e.row <;> simp only [perform,b,Bool.false_eq_true,↓reduceIte] at change
    · obtain ⟨rfl',nz⟩ := donor C e change
      subst j
      obtain ⟨x,_,tr,fa,p⟩ := hc _ _ nz
      obtain ⟨good,pos⟩ := strict shape initial he.bud he.recv he.plus he.higher he.block p
        (by grind)
      exact ⟨⟨x,by grind,tr,by grind,good⟩,pos⟩
    · obtain ⟨rfl',nz⟩ := donor (i:=j) (j:=i) (turn C) e change
      subst i
      obtain ⟨_,y,tr,fa,p⟩ := hc e.d j nz
      obtain ⟨good,pos⟩ := strict shape initial he.bud he.recv he.plus he.higher he.block
        (transpose p) (by grind)
      rw [ParityTight.sep_symm]
      exact ⟨⟨by grind,y,by grind,fa,transpose good⟩,by grind⟩
  constructor
  · intro i j nz
    by_cases eq : perform C e i j = C i j
    · exact hc _ _ (eq ▸ nz)
    · exact (changed i j eq).1
  · intro i j tie
    by_cases eq : perform C e i j = C i j
    · exact eq
    have := (changed i j eq).2
    grind

theorem whole (shape : Geometry r buds pts xs ys)
    (initial : g.h = height S (ds++us++zs) a q)
    (hc : Holds r xs ys C) (he : ∀ e ∈ es, Plan g buds pts e) :
    Preserved r xs ys C (runAll C es) := by
  induction es generalizing C with
  | nil => exact ⟨hc,fun _ _ _ => rfl⟩
  | cons e es ih =>
    have k := one shape initial hc (he _ List.mem_cons_self)
    have u := ih k.holds (fun _ h => he _ (List.mem_cons_of_mem _ h))
    exact ⟨u.holds,fun i j t => (u.tight i j t).trans (k.tight i j t)⟩

variable [DecidableLE P] in
theorem partial_run (shape : Geometry r buds pts xs ys)
    (initial : g.h = height S (ds++us++zs) a q)
    (hc : Holds r xs ys C) (he : ∀ e ∈ es, Plan g buds pts e) (x : P) :
    Preserved r xs ys C (trial g.h x C es) := by
  induction es generalizing C with
  | nil => exact ⟨hc,fun _ _ _ => rfl⟩
  | cons e es ih =>
    rw [trial]
    split
    · have k := one shape initial hc (he _ List.mem_cons_self)
      have u := ih k.holds (fun _ h => he _ (List.mem_cons_of_mem _ h))
      exact ⟨u.holds,fun i j t => (u.tight i j t).trans (k.tight i j t)⟩
    · exact ⟨hc,fun _ _ _ => rfl⟩

def relocate (h : Holds r xs ys C) : Ray G B S t ds us zs g a q caps ρ C :=
  {r with
     contact := fun i j nz => (h i j nz).2.2.2.2.contact
     localDF := fun i j nz _ => (h i j nz).2.2.2.2.df
     internal := fun δ hp i j nz => (h i j nz).2.2.2.2.internal δ hp }


variable [DecidableLE P] [DecidableEq J] [DecidableEq F] [DecidableEq P]

/-- A single ray in the initial state supplies all projected versions.
No projected matrix, trial outcome, or trial certificate is assumed. -/
theorem next_step {I : Type} (p : Paths g I)
    (part : (ends (G++U)).Perm (B++N)) (nd : (B++N++ends (ds.map t)).Nodup)
    (old : Basis A rs B) (pos : 0 < defect B (G++U))
    (sepU : ∀ e ∈ G, e ∉ U) (alt : Basis A rs (ends U))
    (rep : Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L)
    (hc : Closed g M)
    (hb : ∀ d ∈ buds, ∀ e ∈ buds, g.block d = g.block e → d = e)
    (initial : g.h = height S (ds++us++zs) a q)
    (df : ∀ i j, M i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j)
    (r : Ray (G++U) B S t ds us zs g a q caps ρ M)
    (shape : Geometry r buds pts xs ys)
    (eps : P) (he : 0 < eps) (half : ∀ x : P, ∃ y, y+y = x) :
    ∃ δ : P, 0 < δ ∧
      let C := clip g M buds pts (δ+δ)
      First g (limit caps) C (δ+δ) ∧
      (∃ L', Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) C L') ∧
      (∀ v l z, History (G++U) B S t v ⟨l,z,ds,ds++us++zs,M,a,q⟩
         ⟨l,z,ds,ds++us++zs,C,r.vert δ,r.cut δ⟩ [none,some (ρ v)]) ∧
      (∀ gs, Rediscovery g buds pts δ C gs →
        Closed (advance g δ) (runAll C gs) → limit caps (δ+δ)) := by
  have h := base shape df
  have ha := feasible shape initial df
  have heach : ∀ e ∈ ops g M buds pts, Plan g buds pts e := fun _ h => plan h
  have types : ∀ e ∈ ops g M buds pts, Typed (dr (ds.map t)) (dc (ds.map t)) e := by
    intro e he
    have ep := heach e he
    exact typed shape ep (by have := ep.higher; grind)
  have all := whole shape initial h heach
  have partials := partial_run shape initial h heach
  exact ParityProgressStep.next_step (xs:=xs) (ys:=ys) p part nd old pos sepU alt rep ha hc hb
    types initial df (relocate all.holds) (fun x => relocate (partials x).holds)
    (fun x i j _ => (partials x).tight i j)
    (fun i j nz => ⟨(all.holds i j nz).1,(all.holds i j nz).2.1⟩) eps he half

#print axioms transpose
#print axioms base
#print axioms feasible
#print axioms frozen
#print axioms strict
#print axioms plan
#print axioms typed
#print axioms one
#print axioms whole
#print axioms partial_run
#print axioms next_step
end ParityClip
