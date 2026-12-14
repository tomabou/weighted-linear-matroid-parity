import ParityBR

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Splitting one crossing of a positive cut into two matched pairs.
Vertices lie in a common type with fresh names reserved for the copies.
Neither graph has to be symmetric away from the live vertices.
-/
namespace ParitySplit
open ParityBR
variable {V : Type}

def side (s C : V → Prop) (i : V) := s i ∧ C i
def other (s C : V → Prop) (i : V) := s i ∧ ¬ C i
def patch (I : V → Prop) (t : V) (i : V) := I i ∨ i = t
def mono (I c : V → Prop) := ∀ i j, I i → I j → c i → c j

/-- A copied marker needs to have the colour of all opposite points
only when the present cut actually separates points on its own side. -/
def CompatibleCuts (I O : V → Prop) (t b : V) (c d : V → Prop) :=
  (∀ i, I i ∨ O i → (c i ↔ d i)) ∧
    ((mono I c ∧ mono O c) ∨
     (∀ i, O i → (c i ↔ d t)) ∨
     (∀ i, I i → (c i ↔ d b)))

structure Cuts (G D : Graph V) (I O : V → Prop) (t b : V) : Prop where
  old : ∀ c, G.pos c → ∃ d, D.pos d ∧ CompatibleCuts I O t b c d
  new : ∀ d, D.pos d → ∃ c, G.pos c ∧ CompatibleCuts I O t b c d
  localCut : ∀ d, D.pos d → mono (patch I t) d ∨ mono (patch O b) d

/-- The copied edges need only contain the selected pair and may
omit other true copies. Edges between the two sides are unrestricted. -/
structure Copy (G D : Graph V) (I : V → Prop) (x y t : V) : Prop where
  kept : ∀ i j, I i → I j → (G.edge i j ↔ D.edge i j)
  on : D.edge x t ∧ D.edge t x
  sub : ∀ i, I i → D.edge i t → G.edge i y
  rev : ∀ i, I i → D.edge t i → G.edge y i

structure Step (G : Graph V) (s : V → Prop) (D : Graph V) (s' : V → Prop)
    (C : V → Prop) (x y t b : V) : Prop where
  pos : G.pos C
  xIn : side s C x
  yOut : other s C y
  freshT : ¬s t
  freshB : ¬s b
  diff : t ≠ b
  added : ∀ i, s' i ↔ s i ∨ i = t ∨ i = b
  positive : ∃ d, D.pos d ∧ ∀ i, s' i → (d i ↔ patch (side s C) t i)
  cuts : Cuts G D (side s C) (other s C) t b
  inside : Copy G D (side s C) x y t
  outside : Copy G D (other s C) y x b

inductive Trace : Graph V → (V → Prop) → Graph V → (V → Prop) → Prop
  | nil {G s} : Trace G s G s
  | cons {G D H s s' w C x y t b m} (ok : Step G s D s' C x y t b)
      (finite : ∃ l : List V, l.Nodup ∧ ∀ i, i ∈ l ↔ side s C i)
      (M : Match G s m) (pick : m x = y)
      (tail : Trace D s' H w) : Trace G s H w

variable {G D : Graph V} {I O s s' C : V → Prop} {x y t b : V} {m n : V → V}

theorem constant {c : V → Prop} {a : Prop} (e : ∀ i, I i → (c i ↔ a)) :
    mono I c := fun i j hi hj h => (e j hj).mpr ((e i hi).mp h)

theorem flip_cut {c d : V → Prop} (a : CompatibleCuts I O t b c d) :
    CompatibleCuts O I b t c d := by
  refine ⟨fun i h => a.1 i h.symm,?_⟩
  rcases a.2 with ⟨u,v⟩|h|h
  · exact .inl ⟨v,u⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem flip (a : Cuts G D I O t b) : Cuts G D O I b t where
  localCut := fun d h => (a.localCut d h).symm
  old := by
    intro c h
    obtain ⟨d,k,r⟩ := a.old c h
    exact ⟨d,k,flip_cut r⟩
  new := by
    intro d h
    obtain ⟨c,k,r⟩ := a.new d h
    exact ⟨c,k,flip_cut r⟩

theorem uniform (a : Cuts G D I O t b) (c : V → Prop) (h : G.pos c) :
    mono I c ∨ mono O c := by
  obtain ⟨_,_,_,e⟩ := a.old c h
  rcases e with p|q|r
  · exact .inl p.1
  · exact .inr (constant q)
  · exact .inl (constant r)

theorem cross_once (M : Match G s m) (hc : G.pos C)
    (inX : side s C x) (outY : other s C y) (xy : m x = y) :
    Match G (patch (side s C) y) m ∧ Match G (patch (other s C) x) m := by
  have yx : m y = x := by rw [←xy,M.inv x inX.1]
  have lock : ∀ i, s i → C i → ¬C (m i) → i = x := by
    intro i hi ci no
    exact M.tight C hc i x ⟨hi,ci,no⟩ ⟨inX.1,inX.2,by rw [xy]; exact outY.2⟩
  constructor
  · apply restrict M (fun _ hi => hi.elim (fun h => h.1) (fun e => e.symm ▸ outY.1))
    intro i hi
    rcases hi with hi | rfl
    · by_cases cm : C (m i)
      · exact .inl ⟨M.maps _ hi.1, cm⟩
      · rw [lock i hi.1 hi.2 cm,xy]
        exact .inr rfl
    · rw [yx]; exact .inl inX
  · apply restrict M (fun _ hi => hi.elim (fun h => h.1) (fun e => e.symm ▸ inX.1))
    intro i hi
    rcases hi with hi | rfl
    · by_cases cm : C (m i)
      · exact .inr (lock (m i) (M.maps _ hi.1) cm (by rw [M.inv i hi.1]; exact hi.2))
      · exact .inl ⟨M.maps _ hi.1,cm⟩
    · rw [xy]; exact .inl outY

/-- If an old cut is constant on the main side and a local alternative
uses the single marker to cross it, the original x--y already crossed it.
Every old match on the rest of the opposite side therefore stays internal. -/
theorem safe (a : Cuts G D I O t b) (M : Match G s m)
    (dis : ∀ i, I i → ¬ O i) (oi : ∀ i, O i → s i)
    (sx : s x) (sy : s y) (ix : I x) (xy : m x = y)
    (A : Match G (patch I y) n)
    (c : V → Prop) (hc : G.pos c)
    (u : V) (hu : patch I y u) (cu : c u) (cn : ¬ c (n u))
    (v : V) (hv : O v ∧ v ≠ y) (mv : O (m v)) (cv : c v) : c (m v) := by
  rcases uniform a c hc with l|r
  · apply Classical.byContradiction; intro bad
    have vv := M.tight c hc v
    have equal : c x ↔ c y := by
      constructor
      · intro hx
        by_cases cy : c y
        · exact cy
        · have e := vv x ⟨oi v hv.1,cv,bad⟩ ⟨sx,hx,by rw [xy]; exact cy⟩
          exact False.elim (dis x ix (e ▸ hv.1))
      · intro hy
        by_cases cx : c x
        · exact cx
        · have e := vv y ⟨oi v hv.1,cv,bad⟩ ⟨sy,hy,by rw [←xy,M.inv x sx]; exact cx⟩
          exact False.elim (hv.2 e)
    have col : ∀ i, patch I y i → (c i ↔ c x) := by
      intro i hi
      rcases hi with hi|rfl
      · exact ⟨l i _ hi ix,l x _ ix hi⟩
      · exact equal.symm
    exact cn ((col _ (A.maps _ hu)).mpr ((col u hu).mp cu))
  · exact r _ _ hv.1 mv cv

theorem splice (a : Cuts G D I O t b) (M : Match G s m)
    (all : ∀ i, s i ↔ I i ∨ O i) (dis : ∀ i, I i → ¬ O i)
    (ix : I x) (oy : O y) (xy : m x = y)
    (M₁ : Match G (patch I y) m)
    (un : ∀ n, Match G s n → ∀ i, s i → n i = m i)
    (A : Match G (patch I y) n) :
    ∀ i, patch I y i → n i = m i := by
  classical
  let J := patch I y
  let R := fun i => O i ∧ i ≠ y
  have sep : ∀ i, J i → ¬R i :=
    fun i hi h => hi.elim (fun k => dis i k h.1) (fun e => h.2 e)
  have split : ∀ i, s i ↔ J i ∨ R i := by
    intro i
    rw [all]
    unfold J R patch
    by_cases he : i = y
    · simp [he,oy]
    · simp [he]
  have back : Match G R m := complement M M₁ sep split
  let f := fun i => if J i then n i else m i
  have f₁ : ∀ i, J i → f i = n i := fun _ hi => if_pos hi
  have f₂ : ∀ i, R i → f i = m i := fun i hi => if_neg (fun h => sep i h hi)
  have meet : ∀ c, G.pos c → ∀ i j, J i → R j →
      c i → ¬c (f i) → c j → c (f j) := by
    intro c hc i j hi hj h u v
    rw [f₂ j hj]
    rw [f₁ i hi] at u
    exact safe a M dis (fun k h => (all k).mpr (.inr h))
      ((all x).mpr (.inl ix)) ((all y).mpr (.inr oy)) ix xy A
      c hc i hi h u j hj (back.maps _ hj).1 v
  have full : Match G s f := by
    constructor
    · intro i hi
      apply (split _).mpr
      rcases (split i).mp hi with h|h
      · rw [f₁ i h]; exact .inl (A.maps _ h)
      · rw [f₂ i h]; exact .inr (back.maps _ h)
    · intro i hi
      rcases (split i).mp hi with h|h
      · rw [f₁ i h,f₁ _ (A.maps _ h),A.inv _ h]
      · rw [f₂ i h,f₂ _ (back.maps _ h),back.inv _ h]
    · intro i hi
      rcases (split i).mp hi with h|h
      · rw [f₁ i h]; exact A.non _ h
      · rw [f₂ i h]; exact back.non _ h
    · intro i hi
      rcases (split i).mp hi with h|h
      · rw [f₁ i h]; exact A.edge _ h
      · rw [f₂ i h]; exact back.edge _ h
    · intro c hc i j hi hj
      rcases (split i).mp hi.1 with u|u <;> rcases (split j).mp hj.1 with v|v
      · rw [f₁ i u] at hi; rw [f₁ j v] at hj
        exact A.tight c hc i j ⟨u,hi.2⟩ ⟨v,hj.2⟩
      · exact False.elim (hj.2.2 (meet c hc i j u v hi.2.1 hi.2.2 hj.2.1))
      · exact False.elim (hi.2.2 (meet c hc j i v u hj.2.1 hj.2.2 hi.2.1))
      · rw [f₂ i u] at hi; rw [f₂ j v] at hj
        exact back.tight c hc i j ⟨u,hi.2⟩ ⟨v,hj.2⟩
  exact fun i hi => (f₁ i hi).symm.trans (un f full i ((split i).mpr (.inl hi)))

theorem few_const {c : V → Prop} (M : Match G (patch I y) m) (u : mono I c) :
    Few (fun i => patch I y i ∧ c i ∧ ¬c (m i)) := by
  intro i j h k
  have meet : ∀ i, patch I y i ∧ c i ∧ ¬c (m i) → i = y ∨ m i = y := by
    intro v hv
    rcases hv.1 with p|p
    · exact .inr ((M.maps v hv.1).resolve_left (fun w => hv.2.2 (u _ _ p w hv.2.1)))
    · exact .inl p
  rcases meet i h with e|e <;> rcases meet j k with f|f
  · exact e.trans f.symm
  · exact False.elim (k.2.2 (by rw [f,←e]; exact h.2.1))
  · exact False.elim (h.2.2 (by rw [e,←f]; exact k.2.1))
  · rw [←M.inv i h.1,e,←f,M.inv j k.1]

variable [DecidableEq V]
def swap (y t i : V) := if i = y then t else if i = t then y else i

theorem inv (y t i : V) : swap y t (swap y t i) = i := by
  unfold swap; grind

theorem same (hy : ¬I y) (ht : ¬I t) (i : V) (hi : I i) :
    swap y t i = i := by
  unfold swap; grind

theorem mapped (hy : ¬I y) (ht : ¬I t) (i : V) :
    patch I y i ↔ patch I t (swap y t i) := by
  unfold swap patch; grind

def push (y t : V) (m : V → V) (v : V) := swap y t (m (swap y t v))

theorem move (y t : V) (m : V → V) (i : V) :
    push y t m (swap y t i) = swap y t (m i) := by
  simp only [push, inv]

def Fits (G D : Graph V) (I : V → Prop) (y t : V) :=
  ∀ d, D.pos d → mono I d ∨ ∃ c, G.pos c ∧
     (∀ i, I i → (c i ↔ d i)) ∧ (c y ↔ d t)

theorem carry (hy : ¬I y) (ht : ¬I t) (f : Fits G D I y t)
    (M : Match G (patch I y) m)
    (edge : ∀ i, patch I y i → D.edge (swap y t i) (swap y t (m i))) :
    Match D (patch I t) (push y t m) := by
  have pm : ∀ i, patch I t i → patch I y (swap y t i) := by
    intro i hi
    rw [mapped hy ht,inv]; exact hi
  have inj : ∀ i j, swap y t i = swap y t j → i = j := by
    intro i j he
    rw [←inv y t i,he,inv]
  have basic : Match ⟨D.edge,fun _ => False⟩ (patch I t) (push y t m) := by
    refine ⟨fun i hi => (mapped hy ht _).mp (M.maps _ (pm i hi)),?_,?_,?_,?_⟩
    · intro i hi; rw [push,push,inv,M.inv _ (pm i hi),inv]
    · intro i hi e
      have he := congrArg (swap y t) e
      simp only [push,inv] at he
      exact M.non _ (pm i hi) he
    · intro i hi
      simpa only [push,inv] using edge _ (pm i hi)
    · intro c hc; contradiction
  refine ⟨basic.maps,basic.inv,basic.non,basic.edge,?_⟩
  intro d hd
  rcases f d hd with h|⟨c,hc,eq,tie⟩
  · exact few_const basic h
  have corr : ∀ i, patch I t i → (d i ↔ c (swap y t i)) := by
    intro i hi
    rcases hi with hi|hi
    · rw [same hy ht i hi]; exact (eq i hi).symm
    · rw [hi,show swap y t t = y by unfold swap; grind]; exact tie.symm
  have cap : ∀ i, patch I t i ∧ d i ∧ ¬d (push y t m i) →
      patch I y (swap y t i) ∧ c (swap y t i) ∧ ¬c (m (swap y t i)) := by
    intro i hi
    have t₁ := (corr i hi.1).mp hi.2.1
    have t₂ := mt (corr _ (basic.maps i hi.1)).mpr hi.2.2
    simp only [push,inv] at t₂
    exact ⟨pm i hi.1,t₁,t₂⟩
  exact fun i j hi hj => inj i j (M.tight c hc _ _ (cap i hi) (cap j hj))

omit [DecidableEq V] in
theorem fits (a : Cuts G D I O t b) (oy : O y) :
    Fits G D I y t ∧ Fits D G I t y := by
  constructor
  · intro d hd
    obtain ⟨c,hc,u,q⟩ := a.new d hd
    have h : mono I c → mono I d := fun p i j hi hj c₀ =>
      (u j (.inl hj)).mp (p i j hi hj ((u i (.inl hi)).mpr c₀))
    rcases q with q|q|q
    · exact .inl (h q.1)
    · exact .inr ⟨c,hc,fun i hi => u i (.inl hi),q y oy⟩
    · exact .inl (h (constant q))
  · intro c hc
    obtain ⟨d,hd,u,q⟩ := a.old c hc
    rcases q with q|q|q
    · exact .inl q.1
    · exact .inr ⟨d,hd,fun i hi => (u i (.inl hi)).symm,(q y oy).symm⟩
    · exact .inl (constant q)

theorem forward (p : Copy G D I x y t) (old : ¬I y) (new : ¬I t) (ix : I x)
    (f : Fits G D I y t) (A : Match G (patch I y) m) (xy : m x = y) :
    Match D (patch I t) (push y t m) := by
  have yx : m y = x := by rw [←xy,A.inv x (.inl ix)]
  have target : swap y t y = t := by simp [swap]
  apply carry old new f A
  intro i hi
  rcases hi with h|rfl
  · rw [same old new i h]
    rcases A.maps i (.inl h) with hy|hy
    · rw [same old new _ hy]
      exact (p.kept i _ h hy).mp (A.edge i (.inl h))
    · have he : i = x := by rw [←A.inv i (.inl h),hy,yx]
      rw [hy,target,he]; exact p.on.1
  · rw [yx,target,same old new _ ix]
    exact p.on.2

theorem backward (p : Copy G D I x y t) (old : ¬I y) (new : ¬I t)
    (f : Fits D G I t y) (A : Match D (patch I t) n) :
    Match G (patch I y) (push t y n) := by
  have target : swap t y t = y := by simp [swap]
  apply carry new old f A
  intro i hi
  have edge := A.edge i hi
  rcases A.maps i hi with h|h <;> rcases hi with hi|e
  · rw [same new old i hi,same new old _ h]
    exact (p.kept i _ hi h).mpr edge
  · subst i
    rw [same new old _ h,target]
    exact p.rev _ h edge
  · rw [h] at edge
    rw [same new old i hi,h,target]
    exact p.sub i hi edge
  · exact False.elim (A.non i (.inr e) (e.trans h.symm))

theorem half (a : Cuts G D I O t b) (M : Match G s m)
    (all : ∀ i, s i ↔ I i ∨ O i) (dis : ∀ i, I i → ¬ O i)
    (ix : I x) (oy : O y) (xy : m x = y) (new : ¬I t)
    (M₁ : Match G (patch I y) m)
    (un : ∀ n, Match G s n → ∀ i, s i → n i = m i)
    (p : Copy G D I x y t) : Unique D (patch I t) := by
  have old : ¬I y := fun e => dis y e oy
  obtain ⟨f,g⟩ := fits a oy
  refine ⟨_,forward p old new ix f M₁ xy,?_⟩
  intro n N i hi
  have mm := backward p old new g N
  have he := splice a M all dis ix oy xy M₁ un mm _ ((mapped new old i).mp hi)
  have hswap : swap t y = swap y t := by funext v; unfold swap; grind
  unfold push at he ⊢
  rw [hswap,inv] at he
  rw [←he,inv]

theorem close_even {l : List V} (M : Match D s' n)
    (c : V → Prop) (pc : D.pos c) (nd : l.Nodup)
    (dom : ∀ i, i ∈ l ↔ s' i ∧ c i) (par : l.length % 2 = 0) :
    ∀ i ∈ l, n i ∈ l := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have pi := (dom i).mp hi
  have nq : ¬ c (n i) := fun e => no ((dom _).mpr ⟨M.maps _ pi.1,e⟩)
  have cl : ∀ j ∈ l.erase i, n j ∈ l.erase i := by
    intro j hj
    have p := nd.mem_erase_iff.mp hj
    have pj := (dom j).mp p.2
    have eq : n j ≠ i := by
      intro e
      exact no (by rw [←e,M.inv _ pj.1]; exact p.2)
    apply nd.mem_erase_iff.mpr
    refine ⟨eq,(dom _).mpr ⟨M.maps j pj.1,?_⟩⟩
    exact Classical.byContradiction (fun q =>
      p.1 (M.tight c pc j i ⟨pj.1,pj.2,q⟩ ⟨pi.1,pi.2,nq⟩))
  have r := even M (nd.erase i) (fun j hj => ((dom j).mp (nd.mem_erase_iff.mp hj).2).1) cl
  rw [List.length_erase_of_mem hi] at r
  have := List.length_pos_of_mem hi
  omega

theorem width (a : Step G s D s' C x y t b)
    (finite : ∃ l : List V, l.Nodup ∧ ∀ i, i ∈ l ↔ side s C i)
    (M : Match G (patch (side s C) y) m) :
    ∃ l : List V, l.Nodup ∧ (∀ i, i ∈ l ↔ patch (side s C) t i) ∧ l.length % 2 = 0 := by
  obtain ⟨l,nd,hl⟩ := finite
  have ny : y ∉ l := fun e => a.yOut.2 ((hl y).mp e).2
  have nt : t ∉ l := fun e => a.freshT ((hl t).mp e).1
  have d : ∀ i, i ∈ y::l ↔ patch (side s C) y i := by
    intro i
    simp only [List.mem_cons,hl,patch,or_comm]
  have e := even M (List.nodup_cons.mpr ⟨ny,nd⟩) (fun i h => (d i).mp h)
    (fun i h => (d _).mpr (M.maps _ ((d i).mp h)))
  exact ⟨t::l,List.nodup_cons.mpr ⟨nt,nd⟩,fun i => by
    simp only [List.mem_cons,hl,patch,or_comm],e⟩

omit [DecidableEq V] in
theorem divide (a : Step G s D s' C x y t b) :
    (∀ i, s i ↔ side s C i ∨ other s C i) ∧
    (∀ i, side s C i → ¬other s C i) ∧
    (∀ i, s' i ↔ patch (side s C) t i ∨ patch (other s C) b i) ∧
    (∀ i, patch (side s C) t i → ¬patch (other s C) b i) := by
  have ht := a.freshT
  have hb := a.freshB
  have ne := a.diff
  unfold patch side other
  refine ⟨?_,?_,?_,?_⟩
  · grind
  · grind
  · intro i; rw [a.added]; grind
  · grind

omit [DecidableEq V] in
theorem single (M : Match G s m) (hu : Unique G s) :
    ∀ n, Match G s n → ∀ i, s i → n i = m i := by
  obtain ⟨f,_,e⟩ := hu
  exact fun n hn i hi => (e n hn i hi).trans (e m M i hi).symm

omit [DecidableEq V] in
theorem one (a : Step G s D s' C x y t b)
    (finite : ∃ l : List V, l.Nodup ∧ ∀ i, i ∈ l ↔ side s C i)
    (M : Match G s m) (pick : m x = y) (hu : Unique G s) : Unique D s' := by
  classical
  obtain ⟨old,dis,new,dis'⟩ := divide a
  obtain ⟨A,B⟩ := cross_once M a.pos a.xIn a.yOut pick
  have un := single M hu
  have left := half a.cuts M old dis a.xIn a.yOut pick
    (fun h => a.freshT h.1) A un a.inside
  have right := half (flip a.cuts) M (fun i => (old i).trans or_comm)
    (fun i hi h => dis i h hi) a.yOut a.xIn
    (by rw [←pick,M.inv _ a.xIn.1]) (fun h => a.freshB h.1) B un a.outside
  apply combine dis' new a.cuts.localCut _ left right
  intro n N
  obtain ⟨l,nd,eq,par⟩ := width a finite A
  obtain ⟨c,hc,p⟩ := a.positive
  have inc : ∀ i, patch (side s C) t i → s' i :=
    fun i h => (new i).mpr (.inl h)
  have dom : ∀ i, i ∈ l ↔ s' i ∧ c i := by
    intro i
    rw [eq]
    exact ⟨fun h => ⟨inc _ h,(p i (inc _ h)).mpr h⟩,fun h => (p i h.1).mp h.2⟩
  have lim : Match D (patch (side s C) t) n :=
    restrict N inc (fun i hi => (eq _).mp
      (close_even N c hc nd dom par i ((eq i).mpr hi)))
  exact ⟨lim,complement N lim dis' new⟩

omit [DecidableEq V] in
theorem iterate (a : Trace G s D s') (hu : Unique G s) : Unique D s' := by
  induction a with
  | nil => exact hu
  | cons t f m e _ ih => exact ih (one t f m e hu)

/-- Replace the old transversal by x--t and y--b. -/
def rewire (m : V → V) (x y t b : V) (i : V) :=
  if i = x then t else if i = y then b else if i = t then x else if i = b then y else m i

theorem identify (A : Match G (patch I y) m) (ix : I x) (xy : m x = y)
    (oy : ¬I y) (nt : ¬I t) (nb : ¬I b) (yt : y ≠ t)
    (i : V) (hi : patch I t i) :
    rewire m x y t b i = push y t m i := by
  have yx : m y = x := by rw [←xy,A.inv _ (.inl ix)]
  have different : x ≠ y := fun h => oy (h ▸ ix)
  have xt : x ≠ t := fun h => nt (h ▸ ix)
  rcases hi with hi|rfl
  · rw [push,same oy nt i hi]
    by_cases e : i = x
    · simp [rewire,e,xy,swap]
    have iy : i ≠ y := fun h => oy (h ▸ hi)
    have it : i ≠ t := fun h => nt (h ▸ hi)
    have ib : i ≠ b := fun h => nb (h ▸ hi)
    have im : I (m i) := (A.maps _ (.inl hi)).resolve_right (fun h =>
      e (by rw [←A.inv _ (.inl hi),h,yx]))
    rw [same oy nt _ im]
    simp [rewire,e,iy,it,ib]
  · rw [push,show swap y i i = y by simp [swap,Ne.symm yt],yx,same oy nt _ ix]
    simp [rewire,Ne.symm xt,Ne.symm yt]

omit [DecidableEq V] in
theorem congruent (M : Match G s m) (eq : ∀ i, s i → n i = m i) :
    Match G s n where
  maps := by intro i hi; rw [eq i hi]; exact M.maps _ hi
  inv := by intro i hi; rw [eq i hi,eq _ (M.maps _ hi),M.inv _ hi]
  non := by intro i hi; rw [eq i hi]; exact M.non _ hi
  edge := by intro i hi; rw [eq i hi]; exact M.edge _ hi
  tight := by
    intro c hc i j hi hj
    rw [eq i hi.1] at hi
    rw [eq j hj.1] at hj
    exact M.tight c hc i j hi hj

omit [DecidableEq V] in
theorem glued (u : ∀ i, s i ↔ I i ∨ O i) (l : Match D I n)
    (r : Match D O n) (comp : Compatible D I O) : Match D s n := by
  constructor
  · intro i hi
    exact (u _).mpr (((u i).mp hi).imp (l.maps i) (r.maps i))
  · intro i hi
    exact ((u i).mp hi).elim (l.inv i) (r.inv i)
  · intro i hi
    exact ((u i).mp hi).elim (l.non i) (r.non i)
  · intro i hi
    exact ((u i).mp hi).elim (l.edge i) (r.edge i)
  · intro c hc i j hi hj
    rcases comp c hc with a|a
    · have f : ∀ i, s i ∧ c i ∧ ¬c (n i) → O i ∧ c i ∧ ¬c (n i) :=
        fun i h => ⟨((u i).mp h.1).resolve_left (fun e =>
          h.2.2 (a i _ e (l.maps i e) h.2.1)),h.2⟩
      exact r.tight c hc i j (f i hi) (f j hj)
    · have f : ∀ i, s i ∧ c i ∧ ¬c (n i) → I i ∧ c i ∧ ¬c (n i) :=
        fun i h => ⟨((u i).mp h.1).resolve_right (fun e =>
          h.2.2 (a i _ e (r.maps i e) h.2.1)),h.2⟩
      exact l.tight c hc i j (f i hi) (f j hj)

theorem rewired (a : Step G s D s' C x y t b)
    (M : Match G s m) (pick : m x = y) : Match D s' (rewire m x y t b) := by
  obtain ⟨_,dis,new,_⟩ := divide a
  obtain ⟨A,B⟩ := cross_once M a.pos a.xIn a.yOut pick
  have tx : ¬side s C t := fun h => a.freshT h.1
  have bx : ¬other s C b := fun h => a.freshB h.1
  have oy : ¬side s C y := fun h => dis y h a.yOut
  have ox : ¬other s C x := dis x a.xIn
  have yx : m y = x := by rw [←pick,M.inv _ a.xIn.1]
  apply glued new _ _ a.cuts.localCut
  · apply congruent (forward a.inside oy tx a.xIn (fits a.cuts a.yOut).1 A pick)
    exact identify A a.xIn pick oy tx (fun h => a.freshB h.1)
      (fun e => a.freshT (e ▸ a.yOut.1))
  · apply congruent (forward a.outside ox bx a.yOut (fits (flip a.cuts) a.xIn).1 B yx)
    intro i hi
    rw [←identify B a.yOut yx ox bx (fun h => a.freshT h.1)
      (fun e => a.freshB (e ▸ a.xIn.1)) i hi]
    have ne : x ≠ y := fun e => oy (e ▸ a.xIn)
    have xt : x ≠ t := fun e => a.freshT (e ▸ a.xIn.1)
    have yt : y ≠ t := fun e => a.freshT (e ▸ a.yOut.1)
    have xb : x ≠ b := fun e => a.freshB (e ▸ a.xIn.1)
    have yb : y ≠ b := fun e => a.freshB (e ▸ a.yOut.1)
    have := a.diff
    unfold rewire
    grind

/-- A script supplies a list of local choices only. No proof of a
matching is required after the initial graph. -/
inductive Script [DecidableEq V] : Graph V → (V → Prop) → (V → V) →
    Graph V → (V → Prop) → (V → V) → Prop
  | done {G : Graph V} {s : V → Prop} {m : V → V} : Script G s m G s m
  | next {G D H : Graph V} {s s' w C : V → Prop} {x y t b : V} {m n : V → V} (ok : Step G s D s' C x y t b)
      (finite : ∃ l : List V, l.Nodup ∧ ∀ i, i ∈ l ↔ side s C i)
      (pick : m x = y) (tail : Script D s' (rewire m x y t b) H w n) :
      Script G s m H w n

theorem history (h : Script G s m D s' n) (M : Match G s m) :
    Trace G s D s' ∧ Match D s' n := by
  induction h with
  | done => exact ⟨.nil,M⟩
  | next a l p _ ih =>
    obtain ⟨ts,z⟩ := ih (rewired a M p)
    exact ⟨.cons a l M p ts,z⟩

theorem run (h : Script G s m D s' n) (M : Match G s m) (hu : Unique G s) :
    Match D s' n ∧ Unique D s' := by
  obtain ⟨t,e⟩ := history h M
  exact ⟨e,iterate t hu⟩

#print axioms constant
#print axioms flip_cut
#print axioms flip
#print axioms uniform
#print axioms cross_once
#print axioms safe
#print axioms splice
#print axioms few_const
#print axioms inv
#print axioms same
#print axioms mapped
#print axioms move
#print axioms carry
#print axioms fits
#print axioms forward
#print axioms backward
#print axioms half
#print axioms close_even
#print axioms width
#print axioms divide
#print axioms single
#print axioms one
#print axioms iterate
#print axioms identify
#print axioms congruent
#print axioms glued
#print axioms rewired
#print axioms history
#print axioms run
end ParitySplit
