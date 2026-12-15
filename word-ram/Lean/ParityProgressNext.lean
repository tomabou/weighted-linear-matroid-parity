import ParityProgressRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! From the comparison with the padded basis to existence of an actual
first event. The argument does not assume a nonempty heap, a positive
minimum, or feasibility at any positive step. -/
namespace ParityProgressNext
open Lean.Grind ParityLayout ParityBridge ParityBud ParityProjection ParityGuard
  ParityDefect ParityProgressSlope ParityProgressWitness ParityShieldPort
  ParityProgressRun ParityProgressEdit
variable {V K F P R J : Type} {G U : Pairs V} {B N : List V}
  {S : K → V → Bool} {q : K → P} {cs ds us zs : List K} {a : V → P}
  {t : K → V × V} [Field F] [IntModule P] {δ : P} {xs ys : List V}
  {M L : V → V → F} {k : K} {A : R → V → F} {rs : List R} {g : Frame V J P}
  {caps : List P} {ρ : V → Role}

def limit (caps : List P) (x : P) := ∃ p ∈ caps, x = p+p

theorem separate {i j : V} (dis : ∀ k ∈ cs, S k i = true → S k j = false) :
    sep S q cs i j = depth S q cs i + depth S q cs j := by
  induction cs with
  | nil => rw [sep,depth,depth]; grind
  | cons k ks ih =>
    rw [sep,depth,depth,ih (fun _ m => dis _ (List.mem_cons_of_mem _ m))]
    have := dis _ List.mem_cons_self
    cases l : S k i <;> cases r : S k j <;> simp [l,r] at * <;> grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq V]

/-- Data for an unconstrained affine continuation. The hypothetical motion
can have negative cuts and negative reduced costs. Only intervals on which
neither can happen will be used. -/
structure Ray (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V)
    (ds us zs : List K) (g : Frame V J P) (a : V → P) (q : K → P)
    (caps : List P) (ρ : V → Role) (M : V → V → F) where
  vert : P → V → P
  cut : P → K → P
  motion : ∀ δ, 0 < δ → Motion G B S ds us zs t a (vert δ) q (cut δ) δ
  nonneg : ∀ k ∈ ds++us++zs, 0 ≤ q k
  positive : ∀ p ∈ caps, 0 < p
  prices : ∀ δ, 0 < δ → ∀ k ∈ ds++us++zs,
    q k ≤ cut δ k ∨ (q k ∈ caps ∧ cut δ k = q k - δ)
  speed : ∀ δ, 0 < δ → ∀ v, height S (ds++us++zs) (vert δ) (cut δ) v = move (ρ v) (g.h v) δ
  contact : ∀ i j, M i j ≠ 0 → Outside g i j → ρ i = g.role i ∧ ρ j = g.role j
  localDF : ∀ i j, M i j ≠ 0 → ¬Outside g i j → sep S q (ds++us++zs) i j ≤ a i + a j
  internal : ∀ δ, 0 < δ → ∀ i j, M i j ≠ 0 → ¬Outside g i j →
    vert δ i + vert δ j - sep S (cut δ) (ds++us++zs) i j =
      a i + a j - sep S q (ds++us++zs) i j

omit [DecidableEq V] in
theorem sep_le (S : K → V → Bool) (i j : V) (nn : ∀ k ∈ cs, 0 ≤ q k) :
    sep S q cs i j ≤ depth S q cs i + depth S q cs j := by
  induction cs with
  | nil => simp only [sep,depth]; grind
  | cons k ks ih =>
    have tail := ih (fun _ h => nn _ (List.mem_cons_of_mem _ h))
    have head := nn _ List.mem_cons_self
    rw [sep,depth,depth]
    cases S k i <;> cases S k j <;> simp <;> grind

theorem legal (r : Ray G B S t ds us zs g a q caps ρ M)
    (ha : ParityGuard.Feasible g M) (hc : Closed g M) (hp : 0 < δ)
    (small : ∀ u, Fires g (limit caps) M u → δ+δ ≤ u) :
    (∀ k ∈ ds++us++zs, 0 ≤ r.cut δ k) ∧
    ∀ i j, M i j ≠ 0 → sep S (r.cut δ) (ds++us++zs) i j ≤ r.vert δ i + r.vert δ j := by
  have nn : ∀ k ∈ ds++us++zs, 0 ≤ r.cut δ k := by
    intro k hk
    have base := r.nonneg _ hk
    rcases r.prices _ hp _ hk with eq|⟨m,eq⟩
    · grind
    have := small _ (.inl ⟨_,m,rfl⟩)
    grind
  refine ⟨nn,?_⟩
  intro i j nz
  by_cases ho : Outside g i j
  · have nb := ha _ _ ho nz
    have next : 0 ≤ (advance g δ).h i + (advance g δ).h j := by
      by_cases hm : Converging g i j
      · have hn : g.h i + g.h j ≠ 0 := fun e => nz (hc _ _ ho hm e)
        apply (converging_time hm).1.mp
        exact small _ (.inr ⟨i,j,⟨ho,by grind,hm⟩,rfl,nz⟩)
      exact retreat hp nb hm
    obtain ⟨li,lj⟩ := r.contact i j nz ho
    change 0 ≤ move (g.role i) (g.h i) δ + move (g.role j) (g.h j) δ at next
    rw [←li,←lj,←r.speed _ hp,←r.speed _ hp] at next
    unfold height at next
    have := sep_le S i j nn
    grind
  have old := r.localDF _ _ nz ho
  have eq := r.internal _ hp _ _ nz ho
  grind

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [IntModule P] [DecidableEq V] in
theorem minimum (p : P → Prop) (pool : List P) (all : ∀ u, p u → u ∈ pool)
    (some : ∃ u, p u) : ∃ u, p u ∧ ∀ x, p x → u ≤ x := by
  have find (l : List P) (a : ∃ u ∈ l, p u) : ∃ u, p u ∧ ∀ x ∈ l, p x → u ≤ x := by
    induction l with
    | nil => simp at a
    | cons x xs ih =>
      by_cases h : ∃ u ∈ xs, p u
      · obtain ⟨u,pu,lo⟩ := ih h
        by_cases b : p x ∧ x ≤ u
        · refine ⟨x,b.1,?_⟩
          intro y hy py
          rcases List.mem_cons.mp hy with rfl|m
          · grind
          have := lo y m py
          grind
        refine ⟨u,pu,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|m
        · grind
        exact lo y m py
      obtain ⟨y,hy,py⟩ := a
      have e := (List.mem_cons.mp hy).resolve_right (fun m => h ⟨_,m,py⟩)
      refine ⟨y,py,?_⟩
      intro z hz pz
      have e' := (List.mem_cons.mp hz).resolve_right (fun m => h ⟨_,m,pz⟩)
      grind
  obtain ⟨u,pu⟩ := some
  obtain ⟨x,px,lo⟩ := find pool ⟨_,all _ pu,pu⟩
  exact ⟨x,px,fun y h => lo y (all y h) h⟩

theorem first (r : Ray (G++U) B S t ds us zs g a q caps ρ M)
    (part : (ends (G++U)).Perm (B++N)) (nd : (B++N++ends (ds.map t)).Nodup)
    (old : Basis A rs B) (pos : 0 < defect B (G++U))
    (sepU : ∀ e ∈ G, e ∉ U) (alt : Basis A rs (ends U))
    (rep : Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L)
    (ha : ParityGuard.Feasible g M) (hc : Closed g M)
    (support : ∀ i j, M i j ≠ 0 → i ∈ xs ∧ j ∈ ys)
    (eps : P) (he : 0 < eps) (half : ∀ x : P, ∃ y, y+y = x) :
    ∃ δ : P, 0 < δ ∧ First g (limit caps) M (δ+δ) := by
  have some : ∃ u, Fires g (limit caps) M u := by
    apply Classical.byContradiction
    intro h
    obtain ⟨u,pu,fail⟩ := ParityProgress.blocked S us zs a q part nd old pos sepU alt eps he
    obtain ⟨nn,df⟩ := legal r ha hc pu (fun x p => False.elim (h ⟨x,p⟩))
    rcases fail _ _ _ _ rep (r.motion _ pu) with ⟨k,hk,bad⟩|⟨i,j,nz,bad⟩
    · have := nn _ hk
      grind
    · have := df _ _ nz
      grind
  let pool := caps.map (fun x => x+x) ++ xs.flatMap (fun i => ys.map (deadline g i))
  have all : ∀ x, Fires g (limit caps) M x → x ∈ pool := by
    intro x hx
    rcases hx with ⟨p,hp,e⟩|⟨i,j,_,e,nz⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hp,e.symm⟩)
    obtain ⟨hi,hj⟩ := support _ _ nz
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨_,hj,e⟩⟩)
  obtain ⟨x,fire,lo⟩ := minimum _ pool all some
  have px : 0 < x := by
    rcases fire with ⟨p,hp,e⟩|⟨i,j,hc,e,_⟩
    · have := r.positive _ hp
      grind
    have l := visible hc
    have p := hc.2.1
    grind
  obtain ⟨d,hd⟩ := half x
  exact ⟨d,by grind,by rw [hd]; exact ⟨fire,lo⟩⟩

#print axioms separate
#print axioms sep_le
#print axioms legal
#print axioms minimum
#print axioms first
end ParityProgressNext
