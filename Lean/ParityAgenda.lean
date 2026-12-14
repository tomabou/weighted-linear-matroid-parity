import ParitySplitDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A static list of positive cuts with reserved names. Odd intersection
is required only on the initial vertex set. Choices of current matching
edges are derived during the proof. Complete schedules leave every positive
cut even, and the total signed endpoint price is zero.
-/
namespace ParityAgenda
open Lean.Grind ParityBR ParityBud ParityTight ParitySplit ParitySplitDual
variable {V K P : Type} {E F : V → V → Prop} {G : Graph V}
  {xs ys : List V} {m n : V → V} {S : K → V → Bool} {q : K → P} {cs : List K}

structure Job (K V : Type) where
  key : K
  tip : V
  bud : V

variable {j k : Job K V} {js : List (Job K V)}

def apart (j k : Job K V) := j.key ≠ k.key ∧
  k.tip ≠ j.tip ∧ k.tip ≠ j.bud ∧ k.bud ≠ j.tip ∧ k.bud ≠ j.bud

def expand : List (Job K V) → List V → List V
  | [], xs => xs
  | j::js, xs => expand js (j.tip::j.bud::xs)

theorem size (js : List (Job K V)) (xs : List V) :
    (expand js xs).length = xs.length + 2*js.length := by
  induction js generalizing xs with
  | nil => simp [expand]
  | cons j js ih => rw [expand,ih]; simp only [List.length_cons]; omega

theorem pop_filter (f : V → Bool) : (xs.filter f).length = pop f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : f x <;> simp [pop,he,ih] <;> omega

theorem exists_cross [DecidableEq V] (f : V → Bool) (nd : xs.Nodup)
    (M : Match G (fun i => i ∈ xs) m) (odd : pop f xs % 2 = 1) :
    ∃ x ∈ xs, f x = true ∧ ¬f (m x) = true := by
  apply Classical.byContradiction
  intro h
  have limit : ∀ i ∈ xs.filter f, m i ∈ xs.filter f := by
    intro i hi
    obtain ⟨v,e⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨M.maps i v,
      Classical.byContradiction (fun hn => h ⟨i,v,e,hn⟩)⟩
  have e := even M (List.filter_sublist.nodup nd) (fun i hi => (List.mem_filter.mp hi).1) limit
  rw [pop_filter] at e
  omega

theorem fresh {t b x y v : V} {C : V → Prop} (ft : freeName E v) (nt : v ≠ t)
    (nb : v ≠ b) : freeName (insert E C x y t b) v := by
  intro i
  have := ft i
  have := ft x
  have := ft y
  unfold ParitySplitDual.insert
  grind

variable [IntModule P] [LT P]

structure Ready (S : K → V → Bool) (q : K → P) (cs : List K) (E : V → V → Prop)
    (xs : List V) (j : Job K V) : Prop where
  key : j.key ∈ cs
  pos : 0 < q j.key
  tip : S j.key j.tip = true
  bud : ¬S j.key j.bud = true
  loc : shape S cs (fun i => S j.key i = true) j.tip j.bud
  other : ∀ l ∈ cs, l ≠ j.key → S l j.tip = S l j.bud
  ft : freeName E j.tip
  fb : freeName E j.bud
  odd : pop (S j.key) xs % 2 = 1

structure Agenda (S : K → V → Bool) (q : K → P) (cs : List K) (E : V → V → Prop)
    (xs : List V) (js : List (Job K V)) : Prop where
  all : ∀ j ∈ js, Ready S q cs E xs j
  separate : js.Pairwise apart
  complete : ∀ l ∈ cs, 0 < q l → pop (S l) xs % 2 = 1 → ∃ j ∈ js, j.key = l

theorem next {x y : V} {C : V → Prop} (a : Agenda S q cs E xs (j::js)) :
    Agenda S q cs (insert E C x y j.tip j.bud) (j.tip::j.bud::xs) js := by
  obtain ⟨sep,tail⟩ := List.pairwise_cons.mp a.separate
  have head := a.all j List.mem_cons_self
  refine ⟨?_,tail,?_⟩
  · intro k hk
    obtain ⟨ne,u,v,w,z⟩ := sep k hk
    have ok := a.all k (List.mem_cons_of_mem _ hk)
    refine ⟨ok.key,ok.pos,ok.tip,ok.bud,ok.loc,ok.other,
      fresh ok.ft u v,fresh ok.fb w z,?_⟩
    have := ok.odd
    rw [pop,pop,head.other k.key ok.key (Ne.symm ne)]
    omega
  · intro l hl pos h
    rw [pop,pop] at h
    by_cases he : l = j.key
    · subst l
      have hb : S j.key j.bud = false := by simpa using head.bud
      have := head.odd
      rw [head.tip,hb,Bool.toNat_true,Bool.toNat_false] at h
      omega
    · rw [head.other l hl he] at h
      obtain ⟨k,hk,e⟩ := a.complete l hl pos (by omega)
      exact ⟨k,(List.mem_cons.mp hk).resolve_left (fun eq => he (eq ▸ e.symm)),e⟩

variable [LE P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [OrderedAdd P] in
theorem zero_cut {es : List (V × V)}
    (low : ∀ l ∈ cs, 0 < q l → crosses (S l) es ≤ 1)
    (even : ∀ l ∈ cs, 0 < q l → pop (S l) (ends es) % 2 = 0)
    (nn : ∀ l ∈ cs, 0 ≤ q l) : cost (sep S q cs) es = 0 := by
  induction cs with
  | nil => exact cost_nil _ _ _
  | cons l cs ih =>
    have hz : copies (q l) (crosses (S l) es) = 0 := by
      by_cases h : 0 < q l
      · have := low _ List.mem_cons_self h
        have e := even _ List.mem_cons_self h
        rw [←crossing_parity] at e
        rw [show crosses (S l) es = 0 by omega,copies]
      · have := nn _ List.mem_cons_self
        rw [show q l = 0 by grind,copies_zero]
    rw [cost_cons,hz,ih (fun k hk => low _ (List.mem_cons_of_mem _ hk))
      (fun k hk => even _ (List.mem_cons_of_mem _ hk))
      (fun k hk => nn _ (List.mem_cons_of_mem _ hk))]
    grind

variable [DecidableEq V] (d : Dual G E K P)

omit [OrderedAdd P] in
theorem zero_total (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m)
    (even : ∀ l ∈ d.cs, 0 < d.q l → pop (d.S l) xs % 2 = 0) :
    price d.h xs = 0 := by
  obtain ⟨es,hp,ag⟩ := ParityTight.enumerate nd M
  have eq : cost (sep d.S d.q d.cs) es = price d.h (ends es) := by
    apply eq_edges
    intro e he
    have hi : e.1 ∈ xs := hp.mem_iff.mp (ends_iff.mpr ⟨e,he,.inl rfl⟩)
    have ht := ((d.edge _ _).mp (M.edge _ hi)).2
    rwa [(ag e he).1] at ht
  rw [←price_perm _ hp,←eq]
  refine zero_cut ?_ ?_ d.nonneg
  · intro l hl hq
    apply (crossing_few _ nd hp ag).mpr
    exact M.tight _ ((d.pos _).mpr ⟨l,hl,hq,rfl⟩)
  · intro l hl hq
    rw [pop_perm _ hp]
    exact even _ hl hq

theorem produce (schedule : Agenda d.S d.q d.cs E xs js)
    (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m) :
    (∀ l ∈ d.cs, 0 < d.q l → pop (d.S l) (expand js xs) % 2 = 0) ∧
      ∃ F n, Plan d.S d.q d.cs E xs m F (expand js xs) n := by
  induction js generalizing xs E G m with
  | nil =>
    refine ⟨?_,E,m,Plan.done⟩
    intro l hl hq
    rw [expand]
    have ne : pop (d.S l) xs % 2 ≠ 1 := by
      intro h
      obtain ⟨k,hk,_⟩ := schedule.complete l hl hq h
      exact List.not_mem_nil hk
    omega
  | cons j js ih =>
    have r := schedule.all j List.mem_cons_self
    obtain ⟨x,hx,a,b⟩ := exists_cross _ nd M r.odd
    let C := fun i => d.S j.key i = true
    have geom : Split E d.S d.cs C x (m x) j.tip j.bud :=
      ⟨a,b,r.tip,r.bud,r.loc,r.ft,r.fb⟩
    have pos : G.pos C := (d.pos _).mpr ⟨_,r.key,r.pos,rfl⟩
    obtain ⟨step,nn⟩ := live_step d geom pos hx rfl M nd
    let d' := dual d geom (M.edge x hx)
    have np : Agenda d'.S d'.q d'.cs _ (j.tip::j.bud::xs) js :=
      next (x:=x) (y:=m x) (C:=C) schedule
    obtain ⟨even,F,n,p⟩ := ih d' np nn (rewired step M rfl)
    exact ⟨even,F,n,.cons geom ⟨_,r.key,r.pos,rfl⟩ hx rfl p⟩

theorem complete (schedule : Agenda d.S d.q d.cs E xs js)
    (nd : xs.Nodup) (hu : Unique G (fun i => i ∈ xs)) :
    let ys := expand js xs
    ys.Nodup ∧ ys.length = xs.length + 2 * js.length ∧
    ∃ m F n D, ∃ d' : Dual D F K P,
      Match G (fun i => i ∈ xs) m ∧ Plan d.S d.q d.cs E xs m F ys n ∧
      d'.S = d.S ∧ d'.q = d.q ∧ d'.cs = d.cs ∧
      (∀ l ∈ d'.cs, 0 < d'.q l → pop (d'.S l) ys % 2 = 0) ∧
      price d'.h ys = 0 ∧ Match D (fun i => i ∈ ys) n ∧
      Unique D (fun i => i ∈ ys) ∧ Unique (plain F) (fun i => i ∈ ys) := by
  intro ys
  obtain ⟨m,M,_⟩ := id hu
  obtain ⟨even,F,n,p⟩ := produce d schedule nd M
  obtain ⟨nn,D,f,s,w,c,N,un⟩ := execute d p rfl rfl rfl nd M hu
  have ev : ∀ l ∈ f.cs, 0 < f.q l → pop (f.S l) ys % 2 = 0 := by
    rw [s,w,c]; exact even
  exact ⟨nn,size _ _,m,F,n,D,f,M,p,s,w,c,ev,zero_total f nn N ev,N,un,
    ParityTight.unique f nn un⟩

def Laminar (S : K → V → Bool) (cs : List K) :=
  ∀ a ∈ cs, ∀ b ∈ cs,
    (∀ i, S a i = true → S b i = true) ∨
    (∀ i, S b i = true → S a i = true) ∨
    (∀ i, S a i = true → ¬S b i = true)

omit [DecidableEq V] in
theorem geometry (nest : Laminar S cs) (hj : j.key ∈ cs)
    (ht : S j.key j.tip = true) (hb : ¬S j.key j.bud = true)
    (same : ∀ l ∈ cs, l ≠ j.key → S l j.tip = S l j.bud) :
    shape S cs (fun i => S j.key i = true) j.tip j.bud := by
  intro k hk
  by_cases eq : k = j.key
  · subst k
    exact .inr (.inr ⟨fun _ h => h,fun _ h => by simpa using h⟩)
  have equal := same k hk eq
  rcases nest j.key hj k hk with h|h|h
  · exact .inl (fun i hi => (h i hi).trans ((h _ ht).symm.trans equal))
  · have no : ∀ i, ¬S j.key i = true → S k i = false := by
      intro i hi
      simpa using (mt (h i) hi)
    exact .inr (.inl (fun i hi => (no i hi).trans ((no _ hb).symm.trans equal.symm)))
  · have no : ∀ i, S j.key i = true → S k i = false := by
      intro i hi; simpa using (h i hi)
    exact .inl (fun i hi => (no i hi).trans ((no _ ht).symm.trans equal))

#print axioms size
#print axioms pop_filter
#print axioms exists_cross
#print axioms fresh
#print axioms next
#print axioms zero_cut
#print axioms zero_total
#print axioms produce
#print axioms complete
#print axioms geometry
end ParityAgenda
