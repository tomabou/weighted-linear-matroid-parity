import ParityProgressNext

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Composition with the v9 partial projection schedule. -/
namespace ParityProgressStep
open Lean.Grind ParityLayout ParityBridge ParityBud ParityProjection ParityGuard
  ParityDefect ParityProgressSlope ParityProgressWitness ParityShieldPort
  ParityProgressRun ParityProgressEdit ParityProgressNext ParityInsertFlow
variable {V K F P R J : Type} {G U : Pairs V} {B N : List V}
  {S : K → V → Bool} {q : K → P} {cs ds us zs : List K} {a : V → P}
  {t : K → V × V} [Field F] [IntModule P] {δ : P} {xs ys : List V}
  {M M' L : V → V → F} {k : K} {A : R → V → F} {rs : List R} {g : Frame V J P}
  {caps : List P} {ρ : V → Role} {buds pts : List V}
  [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V]

/- A freshly created tip and its external sender have equal heights.
The scan frame cannot mark both as senders, even when both have positive
physical velocity. The ray therefore takes a separate role function. -/
omit [Field F] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V] [LE P] [IntModule P] in
theorem hidden_tip {I : Type} (p : Paths g I) (r tip : V) (distinct : r ≠ tip)
    (send : g.role r = .plus) (equal : g.h r = g.h tip) : g.role tip ≠ .plus := by
  intro ht
  exact distinct (unique_from_paths p r tip send ht equal)

omit [Field F] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V] [LE P] in
theorem empty_depth {x : V} (h : ∀ k ∈ cs, S k x = true → q k = 0) :
    depth S q cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [depth,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    split
    · rename_i e
      rw [h _ List.mem_cons_self e]
      grind
    · grind

omit [Field F] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V] [LE P] in
theorem birth {I : Type} (p : Paths g I) (r tip bud : V)
    (initial : g.h = height S cs a q) (distinct : r ≠ tip) (send : g.role r = .plus)
    (tipNew : ∀ j ∈ cs, S j tip = true → q j = 0)
    (budOut : ∀ j ∈ cs, S j bud = false)
    (df3 : a tip + a bud = 0) (edge : g.h r + g.h bud = 0)
    (phys : ρ tip = .plus) : ρ tip ≠ g.role tip := by
  rw [phys]
  symm
  apply hidden_tip p r tip distinct send
  rw [initial] at edge ⊢
  unfold height at edge ⊢
  have bd : depth S q cs bud = 0 := empty_depth (by
    intro j hj y
    rw [budOut _ hj] at y
    contradiction)
  rw [bd] at edge
  rw [empty_depth tipNew]
  grind

def scan (ρ : V → Role) (visible : V → Bool) (i : V) :=
  if visible i then ρ i else .idle

omit [DecidableEq V] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [LE P] [IntModule P] in
theorem contact {vis : V → Bool} (mask : g.role = scan ρ vis)
    (boundary : ∀ i j, M i j ≠ 0 → Outside g i j → vis i = true ∧ vis j = true)
    (i j : V) (nz : M i j ≠ 0) (out : Outside g i j) :
    ρ i = g.role i ∧ ρ j = g.role j := by
  obtain ⟨x,y⟩ := boundary _ _ nz out
  simp [mask,scan,x,y]

theorem build
    (r : Ray G B S t ds us zs g a q caps ρ M')
    (initial : g.h = height S (ds++us++zs) a q)
    (df : ∀ i j, M i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j)
    (ha : ParityGuard.Feasible g M) (hc : Closed g M)
    (hs : Same g M M')
    (eq : ∀ i j, ¬ Outside g i j → sep S q (ds++us++zs) i j = a i + a j → M' i j = M i j)
    (pos : 0 < δ) (hit : First g (limit caps) M' (δ+δ)) (v : V) (xs ys : List V) :
    History G B S t v ⟨xs,ys,ds,ds++us++zs,M,a,q⟩
      ⟨xs,ys,ds,ds++us++zs,M',r.vert δ,r.cut δ⟩ [none,some (ρ v)] := by
  have ok := same_feasible ha hs
  have df' : ∀ i j, M' i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j := by
    intro i j nz
    by_cases ho : Outside g i j
    · have h := ok _ _ ho nz
      rw [initial] at h
      unfold height at h
      have := sep_le S i j r.nonneg
      grind
    exact r.localDF _ _ nz ho
  have keep : ∀ i j, sep S q (ds++us++zs) i j = a i + a j → M' i j = M i j := by
    intro i j tie
    by_cases ho : Outside g i j
    · apply hs _ _ ho
      rw [initial]
      unfold height
      have := sep_le S i j r.nonneg
      grind
    exact eq _ _ ho tie
  let b : Board V K F P := ⟨xs,ys,ds,ds++us++zs,M',a,q⟩
  have d : Shift G B S t v b us zs (r.vert δ) (r.cut δ) δ (ρ v) := by
    refine ⟨rfl,pos,r.motion _ pos,legal r ok (closed_same hc hs) pos hit.2,?_⟩
    change height _ _ _ _ _ = move (ρ v) (height S (ds++us++zs) a q v) δ
    rw [r.speed _ pos,←initial]
  exact .next (.strict ⟨r.nonneg,df⟩ ⟨r.nonneg,df'⟩ keep) (.next (.dual d) (.empty _))

variable [DecidableLE P] [DecidableEq J] [DecidableEq F] [DecidableEq P]

/-- The projection array depends only on the initial matrix. -/
def ops (g : Frame V J P) (M : V → V → F) (buds pts : List V) :=
  schedule g M (byList g buds pts) pts

def clip (g : Frame V J P) (M : V → V → F) (buds pts : List V) (x : P) :=
  trial g.h x M (ops g M buds pts)

/-- There is an actual positive first event on the clipped panel. This event
preserves the basis representation, induces a witnessed update for every
watchable endpoint, and leaves the stable regime unless a cap fires. -/
theorem next_step {I : Type} (p : Paths g I)
    (part : (ends (G++U)).Perm (B++N)) (nd : (B++N++ends (ds.map t)).Nodup)
    (old : Basis A rs B) (pos : 0 < defect B (G++U))
    (sepU : ∀ e ∈ G, e ∉ U) (alt : Basis A rs (ends U))
    (rep : Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L)
    (ha : ParityGuard.Feasible g M) (hc : Closed g M)
    (hb : ∀ d ∈ buds, ∀ e ∈ buds, g.block d = g.block e → d = e)
    (typed : ∀ e ∈ ops g M buds pts, Typed (dr (ds.map t)) (dc (ds.map t)) e)
    (initial : g.h = height S (ds++us++zs) a q)
    (df : ∀ i j, M i j ≠ 0 → sep S q (ds++us++zs) i j ≤ a i + a j)
    (full : Ray (G++U) B S t ds us zs g a q caps ρ (runAll M (ops g M buds pts)))
    (short : ∀ x, Ray (G++U) B S t ds us zs g a q caps ρ (clip g M buds pts x))
    (eq : ∀ x i j, ¬ Outside g i j → sep S q (ds++us++zs) i j = a i + a j →
      clip g M buds pts x i j = M i j)
    (support : ∀ i j, runAll M (ops g M buds pts) i j ≠ 0 → i ∈ xs ∧ j ∈ ys)
    (eps : P) (he : 0 < eps) (half : ∀ x : P, ∃ y, y+y = x) :
    ∃ δ : P, 0 < δ ∧
      let C := clip g M buds pts (δ+δ)
      let r := short (δ+δ)
      First g (limit caps) C (δ+δ) ∧
      (∃ L', Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) C L') ∧
      (∀ v l z, History (G++U) B S t v ⟨l,z,ds,ds++us++zs,M,a,q⟩
         ⟨l,z,ds,ds++us++zs,C,r.vert δ,r.cut δ⟩ [none,some (ρ v)]) ∧
      (∀ gs, Rediscovery g buds pts δ C gs →
        Closed (advance g δ) (runAll C gs) → limit caps (δ+δ)) := by
  have nd' := (split_dummy _).nodup_iff.mpr (List.nodup_append.mp nd).2.1
  have col := (List.nodup_append.mp nd').2.1
  have repr := projections rep col typed
  obtain ⟨_,fa,same,clips⟩ :=
    admissible (unique_from_paths p) ha (byList g buds pts) pts
  obtain ⟨δ,hδ,fire⟩ := ParityProgressNext.first full part nd old pos sepU alt repr
      fa (closed_same hc same) support eps he half
  obtain ⟨_,hit,_,change⟩ := local_step p ha hc hb hδ fire
  exact ⟨δ,hδ,hit,trials rep col typed g.h (δ+δ),
    build (short _) initial df ha hc (clips _).2 (eq _) hδ hit,change⟩

#print axioms hidden_tip
#print axioms empty_depth
#print axioms birth
#print axioms contact
#print axioms build
#print axioms next_step
end ParityProgressStep
