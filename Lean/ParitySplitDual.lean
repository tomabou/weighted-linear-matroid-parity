import ParityTight
import ParitySplit

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Dual prices of the two restricted copies in Augment, Step 1.
All names are reserved in advance. Future cut incidences can already
be recorded at a fresh name, since it has no old incident edge.
-/
namespace ParitySplitDual
open Lean.Grind ParityBR ParityBud ParityTight ParitySplit

variable {V K P : Type} {G : Graph V} {E : V → V → Prop}
  {C I s : V → Prop} {x y t b : V} {S : K → V → Bool} {cs : List K}

def freeName (E : V → V → Prop) (t : V) := ∀ i, ¬E i t ∧ ¬E t i

/-- The first option covers strict ancestors and disjoint cuts. The
second covers strict descendants. The last option is the split cut. -/
def shape (S : K → V → Bool) (cs : List K) (C : V → Prop) (t b : V) :=
  ∀ k ∈ cs, (∀ i, C i → S k i = S k b) ∨ (∀ i, ¬C i → S k i = S k t) ∨
    ((∀ i, C i → S k i = true) ∧ (∀ i, ¬C i → S k i = false))

def regular (S : K → V → Bool) (cs : List K) (I : V → Prop) (x y t : V) :=
  ∀ k ∈ cs, ∀ i, I i → S k i = S k x ∨ S k t = S k y

theorem first (a : shape S cs C t b) (hx : C x) (hy : ¬ C y) :
    regular S cs C x y t := by
  intro k hk i hi
  rcases a k hk with h|h|h
  · exact .inl ((h i hi).trans (h x hx).symm)
  · exact .inr (h y hy).symm
  · exact .inl ((h.1 i hi).trans (h.1 x hx).symm)

theorem second (a : shape S cs C t b) (hx : C x) (hy : ¬ C y) :
    regular S cs (fun i => ¬ C i) y x b := by
  intro k hk i hi
  rcases a k hk with h|h|h
  · exact .inr (h x hx).symm
  · exact .inl ((h i hi).trans (h y hy).symm)
  · exact .inl ((h.2 i hi).trans (h.2 y hy).symm)

def insert (E : V → V → Prop) (C : V → Prop) (x y t b i j : V) :=
  E i j ∨
  (j = t ∧ C i ∧ E i y) ∨ (i = t ∧ C j ∧ E y j) ∨
  (j = b ∧ ¬C i ∧ E i x) ∨ (i = b ∧ ¬C j ∧ E x j)

structure Split (E : V → V → Prop) (S : K → V → Bool) (cs : List K)
    (C : V → Prop) (x y t b : V) : Prop where
  inside : C x
  outside : ¬ C y
  tip : C t
  bud : ¬ C b
  loc : shape S cs C t b
  ft : freeName E t
  fb : freeName E b

variable [IntModule P]

theorem rectangle (q : K → P) (a : regular S cs I x y t) (i : V) (hi : I i) :
    sep S q cs i t + sep S q cs x y = sep S q cs i y + sep S q cs x t := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    have h := ih (fun j hj => a j (List.mem_cons_of_mem _ hj))
    simp only [sep]
    rcases a k List.mem_cons_self i hi with e|e <;> rw [e] <;> grind

variable [LE P] [LT P] (d : Dual G E K P)

def newH [DecidableEq V] (x y t b i : V) :=
  if i = t then sep d.S d.q d.cs x t - d.h x
  else if i = b then sep d.S d.q d.cs y b - d.h y
  else d.h i

def graph [DecidableEq V] (C : V → Prop) (x y t b : V) : Graph V where
  edge := fun i j => insert E C x y t b i j ∧
    sep d.S d.q d.cs i j = newH d x y t b i + newH d x y t b j
  pos := G.pos

variable (a : Split E d.S d.cs C x y t b)
include a in
theorem different : t ≠ b := fun e => a.bud (e ▸ a.tip)

variable [DecidableEq V]
include a in
theorem keep (i j : V) (he : E i j) :
    newH d x y t b i = d.h i ∧ newH d x y t b j = d.h j := by
  have it : i ≠ t := fun e => (a.ft j).2 (e ▸ he)
  have ib : i ≠ b := fun e => (a.fb j).2 (e ▸ he)
  have jt : j ≠ t := fun e => (a.ft i).1 (e ▸ he)
  have jb : j ≠ b := fun e => (a.fb i).1 (e ▸ he)
  simp [newH,it,ib,jt,jb]

include a in
theorem tip_slack (pick : G.edge x y) (i : V) (hi : C i) :
    d.h i + newH d x y t b t - sep d.S d.q d.cs i t =
      d.h i + d.h y - sep d.S d.q d.cs i y := by
  have h := rectangle d.q (first a.loc a.inside a.outside) i hi
  have hp := ((d.edge x y).mp pick).2
  simp only [newH,↓reduceIte]
  grind

include a in
theorem bud_slack (pick : G.edge x y) (i : V) (hi : ¬ C i) :
    d.h i + newH d x y t b b - sep d.S d.q d.cs i b =
      d.h i + d.h x - sep d.S d.q d.cs i x := by
  have h := rectangle d.q (second a.loc a.inside a.outside) i hi
  have hp := ((d.edge x y).mp pick).2
  rw [sep_symm _ _ _ y x] at h
  rw [newH,if_neg (Ne.symm (different d a)),if_pos rfl]
  grind

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def dual (pick : G.edge x y) :
    Dual (graph d C x y t b) (insert E C x y t b) K P where
  h := newH d x y t b
  S := d.S
  q := d.q
  cs := d.cs
  nonneg := d.nonneg
  edge := fun _ _ => Iff.rfl
  pos := d.pos
  feasible := by
    intro i j hij
    rcases hij with e | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩
    · have k := keep d a i j e
      rw [k.1,k.2]; exact d.feasible _ _ e
    · rw [(keep d a i y e).1]
      have := tip_slack d a pick i h
      have := d.feasible _ _ e
      grind
    · rw [(keep d a y j e).2,sep_symm]
      have := tip_slack d a pick j h
      have f := d.feasible _ _ e
      rw [sep_symm] at f
      grind
    · rw [(keep d a i x e).1]
      have := bud_slack d a pick i h
      have := d.feasible _ _ e
      grind
    · rw [(keep d a x j e).2,sep_symm]
      have := bud_slack d a pick j h
      have f := d.feasible _ _ e
      rw [sep_symm] at f
      grind

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
include a in
theorem equality_copy (pick : G.edge x y) (i j : V) :
    (graph d C x y t b).edge i j ↔ insert G.edge C x y t b i j := by
  constructor
  · rintro ⟨hij,eq⟩
    rcases hij with e | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩ | ⟨rfl,h,e⟩
    · have k := keep d a i j e
      rw [k.1,k.2] at eq
      exact .inl ((d.edge _ _).mpr ⟨e,eq⟩)
    · have c := tip_slack d a pick i h
      rw [(keep d a i y e).1] at eq
      exact .inr (.inl ⟨rfl,h,(d.edge _ _).mpr ⟨e,by grind⟩⟩)
    · have c := tip_slack d a pick j h
      rw [(keep d a y j e).2,sep_symm] at eq
      refine .inr (.inr (.inl ⟨rfl,h,(d.edge _ _).mpr ⟨e,?_⟩⟩))
      rw [sep_symm]; grind
    · have c := bud_slack d a pick i h
      rw [(keep d a i x e).1] at eq
      exact .inr (.inr (.inr (.inl ⟨rfl,h,(d.edge _ _).mpr ⟨e,by grind⟩⟩)))
    · have c := bud_slack d a pick j h
      rw [(keep d a x j e).2,sep_symm] at eq
      refine .inr (.inr (.inr (.inr ⟨rfl,h,(d.edge _ _).mpr ⟨e,?_⟩⟩)))
      rw [sep_symm]; grind
  · rintro (he | ⟨rfl,h,he⟩ | ⟨rfl,h,he⟩ | ⟨rfl,h,he⟩ | ⟨rfl,h,he⟩)
    · obtain ⟨e,f⟩ := (d.edge _ _).mp he
      have k := keep d a i j e
      exact ⟨.inl e,by rw [k.1,k.2]; exact f⟩
    · obtain ⟨e,f⟩ := (d.edge _ _).mp he
      refine ⟨.inr (.inl ⟨rfl,h,e⟩),?_⟩
      have c := tip_slack d a pick i h
      rw [(keep d a i y e).1]; grind
    · obtain ⟨e,f⟩ := (d.edge _ _).mp he
      refine ⟨.inr (.inr (.inl ⟨rfl,h,e⟩)),?_⟩
      have c := tip_slack d a pick j h
      rw [sep_symm] at f
      rw [(keep d a y j e).2,sep_symm]; grind
    · obtain ⟨e,f⟩ := (d.edge _ _).mp he
      refine ⟨.inr (.inr (.inr (.inl ⟨rfl,h,e⟩))),?_⟩
      have c := bud_slack d a pick i h
      rw [(keep d a i x e).1]; grind
    · obtain ⟨e,f⟩ := (d.edge _ _).mp he
      refine ⟨.inr (.inr (.inr (.inr ⟨rfl,h,e⟩))),?_⟩
      have c := bud_slack d a pick j h
      rw [sep_symm] at f
      rw [(keep d a x j e).2,sep_symm]; grind

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq V] in
include a in
theorem local_shape (c : V → Prop) (hc : G.pos c) :
    (∀ i, C i → (c i ↔ c b)) ∨ (∀ i, ¬C i → (c i ↔ c t)) ∨
      (∀ i, c i ↔ C i) := by
  obtain ⟨k,hk,_,rfl⟩ := (d.pos c).mp hc
  rcases a.loc k hk with e|e|e
  · exact .inl (fun i hi => by simp only [e i hi])
  · exact .inr (.inl (fun i hi => by simp only [e i hi]))
  · refine .inr (.inr ?_)
    intro i
    by_cases h : C i
    · exact iff_of_true (e.1 i h) h
    · exact iff_of_false (by simp [e.2 i h]) h

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq V] in
include a in
theorem compat (s : V → Prop) (c : V → Prop) (hc : G.pos c) :
    CompatibleCuts (side s C) (other s C) t b c c := by
  refine ⟨fun i _ => Iff.rfl,?_⟩
  rcases local_shape d a c hc with e|e|e
  · exact .inr (.inr (fun i hi => e i hi.2))
  · exact .inr (.inl (fun i hi => e i hi.2))
  · exact .inl ⟨fun _ j _ hj _ => (e j).mpr hj.2,
      fun i _ hi _ h => False.elim (hi.2 ((e i).mp h))⟩

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
include a in
theorem nesting (s : V → Prop) :
    Cuts G (graph d C x y t b) (side s C) (other s C) t b where
  old := fun c hc => ⟨c,hc,compat d a s c hc⟩
  new := fun c hc => ⟨c,hc,compat d a s c hc⟩
  localCut := by
    intro c hc
    have it : ∀ i, patch (side s C) t i → C i := by
      rintro i (h|rfl)
      · exact h.2
      · exact a.tip
    have ob : ∀ i, patch (other s C) b i → ¬ C i := by
      rintro i (h|rfl)
      · exact h.2
      · exact a.bud
    rcases local_shape d a c hc with e|e|e
    · exact .inl (constant (a:=c b) (fun i h => e i (it i h)))
    · exact .inr (constant (a:=c t) (fun i h => e i (ob i h)))
    · exact .inl (fun _ j _ hj _ => (e j).mpr (it j hj))

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
include a in
theorem split_step (pos : G.pos C) (hx : s x) (hy : s y)
    (ht : ¬s t) (hb : ¬s b) (pick : G.edge x y) (back : G.edge y x) :
    Step G s (graph d C x y t b) (fun i => s i ∨ i = t ∨ i = b) C x y t b := by
  have old : ∀ i j, s i → s j → (G.edge i j ↔ (graph d C x y t b).edge i j) := by
    intro i j hi hj
    rw [equality_copy d a pick]
    unfold insert
    grind
  have nt : freeName G.edge t := fun i =>
    ⟨fun h => (a.ft i).1 (((d.edge _ _).mp h).1),
     fun h => (a.ft i).2 (((d.edge _ _).mp h).1)⟩
  have nb : freeName G.edge b := fun i =>
    ⟨fun h => (a.fb i).1 (((d.edge _ _).mp h).1),
     fun h => (a.fb i).2 (((d.edge _ _).mp h).1)⟩
  have ne := different d a
  refine ⟨pos,⟨hx,a.inside⟩,⟨hy,a.outside⟩,ht,hb,ne,fun _ => Iff.rfl,
    ⟨C,pos,?_⟩,nesting d a s,?_,?_⟩
  · intro i hi
    unfold patch side
    have := a.tip
    have := a.bud
    grind
  · refine ⟨fun i j hi hj => old i j hi.1 hj.1,?_,?_,?_⟩
    · rw [equality_copy d a pick,equality_copy d a pick]
      exact ⟨.inr (.inl ⟨rfl,a.inside,pick⟩),.inr (.inr (.inl ⟨rfl,a.inside,back⟩))⟩
    · intro i hi e
      have := hi.1
      rw [equality_copy d a pick] at e
      unfold insert at e
      have := nt i
      grind
    · intro i hi e
      have := hi.1
      rw [equality_copy d a pick] at e
      unfold insert at e
      have := nt i
      grind
  · refine ⟨fun i j hi hj => old i j hi.1 hj.1,?_,?_,?_⟩
    · rw [equality_copy d a pick,equality_copy d a pick]
      exact ⟨.inr (.inr (.inr (.inl ⟨rfl,a.outside,back⟩))),
        .inr (.inr (.inr (.inr ⟨rfl,a.outside,pick⟩)))⟩
    · intro i hi e
      have := hi.1
      rw [equality_copy d a pick] at e
      unfold insert at e
      have := nb i
      grind
    · intro i hi e
      have := hi.1
      rw [equality_copy d a pick] at e
      unfold insert at e
      have := nb i
      grind

/- The plan mentions the support, cut geometry and mate choices.
   No edge tightness or later dual feasibility is required as input. -/
inductive Plan (S : K → V → Bool) (q : K → P) (cs : List K) [DecidableEq V] :
    (V → V → Prop) → List V → (V → V) → (V → V → Prop) → List V → (V → V) → Prop
  | done {E xs m} : Plan S q cs E xs m E xs m
  | cons {E F xs ys m n C x y t b}
      (geom : Split E S cs C x y t b)
      (pos : ∃ k ∈ cs, 0 < q k ∧ C = (fun i => S k i = true))
      (hx : x ∈ xs) (xy : m x = y)
      (tail : Plan S q cs (insert E C x y t b) (t::b::xs) (rewire m x y t b) F ys n) :
      Plan S q cs E xs m F ys n

variable {F : V → V → Prop} {xs ys : List V} {m n : V → V}
  {q : K → P}

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem live_step (a : Split E d.S d.cs C x y t b)
    (pos : G.pos C) (hx : x ∈ xs) (xy : m x = y)
    (M : Match G (fun i => i ∈ xs) m) (nd : xs.Nodup) :
    Step G (fun i => i ∈ xs) (graph d C x y t b) (fun i => i ∈ t::b::xs) C x y t b ∧
      (t::b::xs).Nodup := by
  have hy : y ∈ xs := xy ▸ M.maps x hx
  have yx : m y = x := by rw [←xy,M.inv _ hx]
  have pick : G.edge x y := xy ▸ M.edge x hx
  have back : G.edge y x := yx ▸ M.edge y hy
  have ht : t ∉ xs := fun e => (a.ft _).2 (((d.edge _ _).mp (M.edge _ e)).1)
  have hb : b ∉ xs := fun e => (a.fb _).2 (((d.edge _ _).mp (M.edge _ e)).1)
  have ss := split_step d a (s:=fun i => i ∈ xs) pos hx hy ht hb pick back
  have eq : (fun i => i ∈ xs ∨ i = t ∨ i = b) = (fun i => i ∈ t::b::xs) := by
    funext i; apply propext; simp only [List.mem_cons]; grind
  change Step _ _ _ (fun i => i ∈ xs ∨ i = t ∨ i = b) _ _ _ _ _ at ss
  rw [eq] at ss
  exact ⟨ss,by simp [different d a,ht,hb,nd]⟩

theorem execute (p : Plan S q cs E xs m F ys n)
    (ds : d.S = S) (dq : d.q = q) (dc : d.cs = cs)
    (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m)
    (hu : Unique G (fun i => i ∈ xs)) :
    ys.Nodup ∧ ∃ D : Graph V, ∃ d' : Dual D F K P, d'.S = S ∧ d'.q = q ∧ d'.cs = cs ∧
      Match D (fun i => i ∈ ys) n ∧ Unique D (fun i => i ∈ ys) := by
  induction p generalizing G with
  | done => exact ⟨nd,G,d,ds,dq,dc,M,hu⟩
  | @cons E F xs ys m n C x y t b geom pos hx xy _ ih =>
    have a : Split E d.S d.cs C x y t b := by rw [ds,dc]; exact geom
    have hp : G.pos C := (d.pos C).mpr (by rw [ds,dq,dc]; exact pos)
    obtain ⟨step,nn⟩ := live_step d a hp hx xy M nd
    have pick : G.edge x y := xy ▸ M.edge x hx
    have fin : ∃ l : List V, l.Nodup ∧ ∀ i, i ∈ l ↔ side (fun j => j ∈ xs) C i := by
      classical
      exact ⟨xs.filter (fun i => decide (C i)),List.filter_sublist.nodup nd,
        fun i => by simp [side]⟩
    exact ih (dual d a pick) ds dq dc nn (rewired step M xy) (one step fin M xy hu)

theorem support (p : Plan d.S d.q d.cs E xs m F ys n)
    (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m)
    (hu : Unique G (fun i => i ∈ xs)) :
    ys.Nodup ∧ Match (plain F) (fun i => i ∈ ys) n ∧ Unique (plain F) (fun i => i ∈ ys) := by
  obtain ⟨nn,_,f,_,_,_,N,un⟩ := execute d p rfl rfl rfl nd M hu
  exact ⟨nn,ParityTight.forget f N,ParityTight.unique f nn un⟩

#print axioms first
#print axioms second
#print axioms rectangle
#print axioms different
#print axioms keep
#print axioms tip_slack
#print axioms bud_slack
#print axioms equality_copy
#print axioms local_shape
#print axioms compat
#print axioms nesting
#print axioms split_step
#print axioms live_step
#print axioms execute
#print axioms support
end ParitySplitDual
