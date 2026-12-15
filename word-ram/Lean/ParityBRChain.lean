import ParityBR

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# From the switched entry to arbitrarily many forced pairs
The peeling order is a certificate for the edge exclusions in Case 1b.
It refers only to the graph, the ordered boundary, and the path blocks.
It is independent of the proposed matching and of the particular loss set.
-/
namespace ParityBRChain
open ParityBR
variable {V : Type} {G : Graph V} {W : List V}
variable {m : V → V} {Z past mark boundary exitA exitX : V → Prop}

structure Secured (W : List V) (Z : V → Prop) (m : V → V) (past : V → Prop) : Prop where
  live : ∀ i, past i → stays W Z i
  shut : ∀ i, past i → past (m i)

theorem unseen (M : Match G (stays W Z) m) (s : Secured W Z m past)
    {y : V} (hy : stays W Z y) (new : ¬past y) : ¬past (m y) := by
  intro old
  exact new (by rw [←M.inv y hy]; exact s.shut _ old)

def Late (q : Weave V) [DecidableEq V] (boundary : V → Prop) (x i : V) :=
  boundary i ∧ (labels q).idxOf x ≤ (labels q).idxOf i

def Only (G : Graph V) (J : List V) (v : V) (ok : V → Prop) :=
  ∀ E : V → Prop, (∀ i, E i → i ∈ J ∧ ok i) → Allowed G E →
    ∀ m, Match G (stays J E) m → ∀ i, E i ↔ i = v

def external (J : List V) (m : V → V) (i : V) := i ∈ J ∧ m i ∉ J

theorem departed {J : List V} (M : Match G (stays W Z) m)
    (alive : ∀ i ∈ J, stays W Z i) :
    Match G (stays J (external J m)) m := by
  apply restrict M (fun _ h => alive _ h.1)
  intro y hy
  have inside : m y ∈ J := by
    apply Classical.byContradiction
    exact fun out => hy.2 ⟨hy.1,out⟩
  exact ⟨inside,fun e => e.2 (by rw [M.inv y (alive _ hy.1)]; exact hy.1)⟩

theorem quota {J : List V} (M : Match G (stays W Z) m)
    (alive : ∀ i ∈ J, stays W Z i)
    (isolated : ∀ c, G.pos c → ∀ i ∈ J, c i → ∀ y ∈ W, c y → y ∈ J) :
    Allowed G (external J m) := by
  intro c hc i j hi hj
  have crossed : ∀ z, c z ∧ external J m z → stays W Z z ∧ c z ∧ ¬ c (m z) := by
    intro z hz
    have h := alive z hz.2.1
    exact ⟨h,hz.1,fun eq => hz.2.2 (isolated c hc z hz.2.1 hz.1 _ (M.maps z h).1 eq)⟩
  exact M.tight c hc i j (crossed _ hi) (crossed _ hj)

variable [DecidableEq V]

/-- ok marks eligible J-port vertices at or after v in child order.
mark bounds all potential deletions in W. The PD clause is a condition
on all edges reaching the still unpeeled part, not on a matching. -/
structure Stage (G : Graph V) (W : List V) (mark past : V → Prop) where
  J : List V
  I : List V
  v : V
  s : V
  ok : V → Prop
  exit : V → Prop
  ord : List V
  space : ∀ i ∈ J, i ∈ W ∧ ¬mark i ∧ ¬past i
  isolated : ∀ c, G.pos c → ∀ i ∈ J, c i → ∀ y ∈ W, c y → y ∈ J
  br5 : Only G J v ok
  gate : Gate G W I ord s exit
  distinct : v ∉ I
  pd : ∀ i ∈ J, ∀ j ∈ W, j ∉ J → ¬past j → G.edge i j →
    ok i ∧ (i = v → j ∈ I ∧ exit j ∧ ord.idxOf s ≤ ord.idxOf j)

def more (d : Stage G W mark past) (i : V) := past i ∨ i ∈ d.J ∨ i ∈ d.I

theorem force (M : Match G (stays W Z) m) (allowed : Allowed G Z)
    (eligible : ∀ i, Z i → mark i) (s : Secured W Z m past) (d : Stage G W mark past) :
    m d.v = d.s ∧ Secured W Z m (more d) := by
  have alive : ∀ i ∈ d.J, stays W Z i := by
    intro i hi
    exact ⟨(d.space i hi).1,fun e => (d.space i hi).2.1 (eligible i e)⟩
  have edges : ∀ i, external d.J m i → d.ok i ∧
      (i = d.v → m i ∈ d.I ∧ d.exit (m i) ∧ d.ord.idxOf d.s ≤ d.ord.idxOf (m i)) := by
    intro i hi
    have hl := alive _ hi.1
    exact d.pd i hi.1 _ (M.maps i hl).1 hi.2
      (unseen M s hl (d.space _ hi.1).2.2) (M.edge i hl)
  have only := d.br5 _ (fun i hi => ⟨hi.1,(edges i hi).1⟩)
    (quota M alive d.isolated) m (departed M alive)
  have v := (only d.v).mpr rfl
  obtain ⟨mem,exit,after⟩ := (edges _ v).2 rfl
  have hv := alive d.v v.1
  have out := tip_leaves M hv mem d.distinct
  have g := d.gate
  have left := strip M g.inc g.cut allowed g.nd g.odd (.inl out)
  have link := g.br5 _ mem exit after m left
  refine ⟨link,⟨?_,?_⟩⟩
  · intro i hi
    rcases hi with old|j|i'
    · exact s.live _ old
    · exact alive i j
    · exact ⟨g.inc i',exclusion M g.inc g.cut allowed g.nd g.odd out i i'⟩
  · intro i hi
    rcases hi with old|j|i'
    · exact .inl (s.shut _ old)
    · by_cases he : m i ∈ d.J
      · exact .inr (.inl he)
      · have eq := (only i).mp ⟨j,he⟩
        exact .inr (.inr (eq.symm ▸ mem))
    · by_cases he : i = m d.v
      · rw [he,M.inv _ hv]
        exact .inr (.inl v.1)
      · exact .inr (.inr (left.maps i ⟨i',he⟩).1)

inductive Peel (G : Graph V) (W R : List V) (mark : V → Prop) : (V → Prop) → Prop where
  | stop {past : V → Prop} (done : ∀ i ∈ W, mark i → past i ∨ i ∈ R) : Peel G W R mark past
  | next {past : V → Prop} (d : Stage G W mark past) (tail : Peel G W R mark (more d)) :
      Peel G W R mark past

variable {R L : List V} {q : Weave V} {g x t : V}

theorem finish (M : Match G (stays W Z) m) (allowed : Allowed G Z)
    (eligible : ∀ i, Z i → i ∈ W ∧ mark i) (p : Peel G W R mark past)
    (s : Secured W Z m past) : ∀ i, Z i → i ∈ R := by
  induction p with
  | stop done =>
    intro i hi
    obtain ⟨w,b⟩ := eligible _ hi
    exact (done i w b).resolve_left (fun e => (s.live _ e).2 hi)
  | next d _ ih =>
    exact ih (force M allowed (fun i hi => (eligible _ hi).2) s d).2

def first (t : V) (L : List V) (i : V) := i = t ∨ i ∈ L

theorem locked (f : Fork G W L R q t x exitA exitX boundary)
    (test : Test G W q x g boundary Z) (M : Match G (stays W Z) m) :
    Secured W Z m (first t L) := by
  obtain ⟨a,b,c,d⟩ := case_one_a f test M
  constructor
  · intro i hi
    rcases hi with h|h
    · subst i
      exact ⟨f.fresh,fun hz => f.notEligible (test.loss _ hz).2.1⟩
    · exact ⟨f.first.inc h,c i h⟩
  · intro i hi
    rcases hi with h|h
    · subst i; rw [a]; exact .inr f.first.point
    · by_cases e : i = q.a
      · rw [e,b]; exact .inl rfl
      · exact .inr (d.maps i ⟨h,e⟩).1

/-- Any admissible matching forces exactly the requested singleton loss. -/
theorem br5 (f : Fork G W L R q t x exitA exitX boundary)
    (test : Test G W q x g boundary Z) (M : Match G (stays W Z) m)
    (p : Peel G W R (Late q boundary x) (first t L))
    (inheritX : ∀ z ∈ R, boundary z → exitX z) :
    ∀ i, Z i ↔ i = x := by
  have rem := finish M test.quota test.loss p (locked f test M)
  have orderX := f.last.order_mem x f.last.point f.last.eligible
  have one : ∀ z, Z z → z = x := by
    intro z hz
    have h := rem z hz
    obtain ⟨-,eligible,rank⟩ := test.loss z hz
    have ez := inheritX z h eligible
    have orderZ := f.last.order_mem z h ez
    have near := (relative (weave q).2 f.ordered orderX orderZ).mpr rank
    exact f.last.br5 z h ez near m
      (strip M f.last.inc f.last.cut test.quota f.last.nd f.last.odd (.inr ⟨h,hz⟩))
  obtain ⟨v,_,hv⟩ := pending M f.distinct f.odd
  exact fun i => ⟨one i,fun e => (e.trans (one v hv).symm).symm ▸ hv⟩

theorem singleton_gate (G : Graph V) (W order : List V) (x : V)
    (inside : x ∈ W) (rank : x ∈ order) :
    Gate G W [x] order x (fun _ => True) := by
  refine ⟨List.mem_cons_self,?_,?_,trivial,by simp,rfl,.inl ?_,?_⟩
  · intro i hi; exact (List.mem_singleton.mp hi).symm ▸ inside
  · intro i hi _; exact (List.mem_singleton.mp hi).symm ▸ rank
  · exact fun _ _ u v => (List.mem_singleton.mp u).trans (List.mem_singleton.mp v).symm
  · exact fun _ h _ _ _ _ => List.mem_singleton.mp h

theorem singleton_only (G : Graph V) (v : V) (ok : V → Prop) :
    Only G [v] v ok := by
  intro E includes _ m M
  obtain ⟨w,h,e⟩ := pending M (by simp) rfl
  have hv : E v := List.mem_singleton.mp h ▸ e
  exact fun i => ⟨fun hi => List.mem_singleton.mp (includes i hi).1,fun eq => eq.symm ▸ hv⟩

/- Concrete five-vertex local configuration. The second entry precedes
the first in the extended order. The matching exists and the peel has
a genuine next step. -/
def small : Graph Nat :=
  ⟨fun i j => (i=0 ∧ (j=1 ∨ j=2)) ∨ ((i=1 ∨ i=2) ∧ j=0) ∨
     (i=3 ∧ j=4) ∨ (i=4 ∧ j=3), fun _ => False⟩
def path : List Nat := [0,1,3,4,2]
def sort : Weave Nat := ⟨[3,4],[],[],[],[],1,2,true⟩
def allowed (i : Nat) := i = 2 ∨ i = 4
def mate (i : Nat) := if i=0 then 1 else if i=1 then 0 else if i=3 then 4 else 3

theorem fork_sample :
    Fork small path [1] [2] sort 0 2 (fun _ => True) (fun _ => True) allowed := by
  refine ⟨by decide,by decide,by decide,by unfold allowed; decide,by decide,by decide,
    by decide,singleton_gate _ _ _ _ (by decide) (by decide),
    singleton_gate _ _ _ _ (by decide) (by decide),fun _ _ _ => trivial,?_⟩
  intro y _ e
  have h : y = 1 ∨ y = 2 := by simpa [small] using e
  rcases h with h|h
  · subst y; exact .inl ⟨by decide,trivial,Nat.le_refl _⟩
  · subst y
    refine .inr ⟨by decide,trivial,Nat.le_refl _,?_⟩
    intro z _ hz
    rcases hz with h|h <;> subst z <;> decide

def stage_sample : Stage small path (Late sort allowed 2) (first 0 [1]) where
  J := [3]
  I := [4]
  v := 3
  s := 4
  ok := fun _ => True
  exit := fun _ => True
  ord := [4]
  space := by simp [path,Late,allowed,first]
  isolated := by simp [small]
  br5 := singleton_only _ _ _
  gate := singleton_gate _ _ _ _ (by decide) (by decide)
  distinct := by decide
  pd := by
    intro i hi j _ _ _ e
    have h : i = 3 := List.mem_singleton.mp hi
    subst i
    have k : j = 4 := by simpa [small] using e
    subst j
    exact ⟨trivial,fun _ => ⟨by decide,trivial,Nat.le_refl _⟩⟩

theorem chain_sample : Peel small path [2] (Late sort allowed 2) (first 0 [1]) := by
  apply Peel.next stage_sample
  apply Peel.stop
  intro i _ hi
  rcases hi.1 with e|e
  · subst i; exact .inr List.mem_cons_self
  · subst i; exact .inl (.inr (.inr List.mem_cons_self))

theorem match_sample : Match small (stays path (fun i => i=2)) mate := by
  constructor
  · intro i h
    simp [stays,path] at h ⊢
    rcases h with ⟨h,ne⟩
    rcases h with h|h|h|h|h <;> subst i <;> first | contradiction | decide
  · intro i h
    rcases h with ⟨h,ne⟩
    simp [path] at h
    rcases h with h|h|h|h|h <;> subst i <;> first | contradiction | decide
  · intro i h
    rcases h with ⟨h,ne⟩
    simp [path] at h
    rcases h with h|h|h|h|h <;> subst i <;> first | contradiction | decide
  · intro i h
    rcases h with ⟨h,ne⟩
    simp [path] at h
    change (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)
    rcases h with h|h|h|h|h <;> subst i <;> first | contradiction | decide
  · intro c hc
    exact False.elim hc

theorem test_sample : Test small path sort 2 1 allowed (fun i => i=2) := by
  refine ⟨.inl rfl,by unfold allowed; decide,.inl rfl,?_,?_⟩
  · intro i h; change i=2 at h; subst i; exact ⟨by decide,.inl rfl,Nat.le_refl _⟩
  · exact fun _ h => False.elim h

theorem example_unique (E : Nat → Prop) (m : Nat → Nat)
    (h : Test small path sort 2 1 allowed E)
    (M : Match small (stays path E) m) :
    m 0 = 1 ∧ m 3 = 4 ∧ ∀ i, E i ↔ i = 2 :=
  ⟨(case_one_a fork_sample h M).1,
    (force M h.quota (fun i hi => (h.loss i hi).2) (locked fork_sample h M) stage_sample).1,
    br5 fork_sample h M chain_sample (fun _ _ _ => trivial)⟩

#print axioms unseen
#print axioms departed
#print axioms quota
#print axioms force
#print axioms finish
#print axioms locked
#print axioms br5
#print axioms singleton_gate
#print axioms singleton_only
#print axioms fork_sample
#print axioms chain_sample
#print axioms match_sample
#print axioms test_sample
#print axioms example_unique
end ParityBRChain
