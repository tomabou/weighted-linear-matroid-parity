import ParityInsertAug

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Post-pivot dummy independence without any post-pivot tip hypotheses

Use two different old-coordinate bases. The first exchanges P*, giving
the bulk pivot. The second exchanges the old P along with every untouched
dummy pair. In the pivoted coordinates those bases differ in precisely
the surviving dummy minor.
-/
namespace ParityPeel
open Lean.Grind ParityRank ParityBridge ParityInsertAug
variable {V R F : Type} [Field F] {M G : V → V → F}
  {X Y Z H L C D E S : List V}

theorem reorder (h : Free M X Y) (a : X.Perm D) (b : Y.Perm E) : Free M D E := by
  intro v hv e he
  apply h v _ e (b.mem_iff.mpr he)
  intro d hd
  exact (lin_perm (fun i => M d i * v i) b).trans (hv d (a.mem_iff.mp hd))

theorem attach {t d : V} (h : Free M X Y) (p : M t d ≠ 0)
    (s : (∀ e ∈ Y, M t e = 0) ∨ (∀ x ∈ X, M x d = 0)) :
    Free M (t::X) (d::Y) := by
  apply ParityInsert.enlarge_free p
  intro v hv
  apply h v
  intro x hx
  have e : dot (ParityBud.schur M t d) Y v x = dot M Y v x := by
    apply congr_lin
    intro y hy
    rw [ParityBud.schur,Field.div_eq_mul_inv]
    rcases s with a|b
    · rw [a y hy]; grind
    · rw [b x hx]; grind
  exact e.symm.trans (hv x hx)

structure Pair (V : Type) where
  row : V
  col : V
  depth : Nat
  inside : V → Prop

/-- Old tip half of BT2 on the submatrix of interest. Each member's tip
is either its row or its column. This allows contacts to descendants,
while its bud has no sparsity obligation. -/
structure Protected (M : V → V → F) (X Y : List V) (ps : List (Pair V)) : Prop where
  nd : ps.Nodup
  pivot : ∀ p ∈ ps, M p.row p.col ≠ 0
  nesting : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p →
    (p.inside q.row ∨ p.inside q.col) → p.depth < q.depth
  outside : ∀ p ∈ ps, (∀ x ∈ X, ¬p.inside x) ∧ (∀ y ∈ Y, ¬p.inside y)
  tip : ∀ p ∈ ps,
    ((∀ y ∈ Y, ¬p.inside y → M p.row y = 0) ∧
      (∀ q ∈ ps, q ≠ p → ¬p.inside q.col → M p.row q.col = 0)) ∨
    ((∀ x ∈ X, ¬p.inside x → M x p.col = 0) ∧
      (∀ q ∈ ps, q ≠ p → ¬p.inside q.row → M q.row p.col = 0))

def Untouched (M : V → V → F) (X Y D E : List V) : Prop :=
  ∃ ps : List (Pair V), Protected M X Y ps ∧ (ps.map Pair.row).Perm D ∧ (ps.map Pair.col).Perm E

variable {ps qs : List (Pair V)}

theorem subset_protected (p : Protected M X Y ps) (h : qs ⊆ ps) (nd : qs.Nodup) :
    Protected M X Y qs where
  nd := nd
  pivot := fun x hx => p.pivot x (h hx)
  nesting := fun x hx y hy => p.nesting x (h hx) y (h hy)
  outside := fun x hx => p.outside x (h hx)
  tip := by
    intro x hx
    rcases p.tip x (h hx) with a|b
    · exact .inl ⟨a.1,fun y hy => a.2 y (h hy)⟩
    · exact .inr ⟨b.1,fun y hy => b.2 y (h hy)⟩

theorem deepest {x : Pair V} (xs : List (Pair V)) :
    ∃ p ∈ x::xs, ∀ q ∈ x::xs, q.depth ≤ p.depth := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨p,hp,e⟩ := ih (x:=y)
    rcases Nat.le_total x.depth p.depth with h|h
    · refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h
      · exact e q hq
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact Nat.le_refl _
      · exact Nat.le_trans (e q hq) h

theorem pre_peel (h : Protected M X Y ps) (base : Free M X Y) :
    Free M (ps.map Pair.row ++ X) (ps.map Pair.col ++ Y) := by
  classical
  generalize nEq : ps.length = n
  induction n using Nat.strongRecOn generalizing ps with
  | ind n ih =>
    subst n
    cases ps with
    | nil => exact base
    | cons x xs =>
      obtain ⟨p,hp,top⟩ := deepest (x:=x) xs
      let ls := (x::xs).erase p
      have e : (x::xs).Perm (p::ls) := List.perm_cons_erase hp
      have sm : ls.length < (x::xs).length := by
        unfold ls; rw [List.length_erase_of_mem hp,List.length_cons]; omega
      have member : ∀ q ∈ ls, q ≠ p ∧ q ∈ x::xs := fun _ hq => h.nd.mem_erase_iff.mp hq
      have ht := subset_protected h (qs:=ls) (fun _ hq => (member _ hq).2) (h.nd.erase p)
      have old := ih ls.length sm ht rfl
      have outside (q : Pair V) (hq : q ∈ ls) : ¬(p.inside q.row ∨ p.inside q.col) := by
        obtain ⟨ne,m⟩ := member q hq
        exact fun eq => Nat.not_lt_of_ge (top q m) (h.nesting p hp q m ne eq)
      apply reorder _ ((e.map Pair.row).append_right X).symm ((e.map Pair.col).append_right Y).symm
      apply attach old (h.pivot p hp)
      rcases h.tip p hp with a|b
      · left
        intro y hy
        rcases List.mem_append.mp hy with hm|hm
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
          exact a.2 q (member q hq).2 (member q hq).1 (fun t => outside q hq (.inr t))
        · exact a.1 y hm ((h.outside p hp).2 y hm)
      · right
        intro y hy
        rcases List.mem_append.mp hy with hm|hm
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
          exact b.2 q (member q hq).2 (member q hq).1 (fun t => outside q hq (.inl t))
        · exact b.1 y hm ((h.outside p hp).1 y hm)

theorem extend (p : Untouched M X Y D E) (base : Free M X Y) :
    D.length = E.length ∧ Free M (X++D) (Y++E) := by
  obtain ⟨ps,h,d,e⟩ := p
  constructor
  · rw [← d.length_eq,← e.length_eq,List.length_map,List.length_map]
  · exact reorder (pre_peel h base) ((d.append_right X).trans List.perm_append_comm)
      ((e.append_right Y).trans List.perm_append_comm)

variable [DecidableEq V]

/-- X is the old row basis. Y is the new row basis. An independent
old-coordinate alternative C ++ E provides column injectivity of the
new minor on D and E, where C are the rows common to the two bases. -/
theorem complement (hp : Product X Y S M G) (hy : Y.Perm (C++D)) (he : E ⊆ S)
    (alt : Basis (column X M) X (C++E)) : Free G D E := by
  intro b hb
  apply independent_cancel C E alt b (mv G E b)
  intro i hi
  have z : mv (column X M) D (mv G E b) i = 0 := by
    apply zero_lin
    intro x hx
    have e : mv G E b x = 0 := hb _ hx
    rw [e]; grind
  have e : mv (column X M) E b i = mv (column X M) Y (mv G E b) i := by
    rw [← mv_comp]
    apply congr_lin
    intro y h
    rw [hp i hi y (he h)]
    rfl
  rw [show mv (column X M) Y (mv G E b) i = mv (column X M) (C++D) (mv G E b) i
        from lin_perm _ hy,mv_split,z] at e
  grind

theorem chart_basis (a : X.Perm (H++L)) (b : Y.Perm (H++Z)) (nx : X.Nodup)
    (ny : Y.Nodup) (size : L.length = Z.length) (fresh : ∀ z ∈ Z, z ∉ X)
    (reg : Free M L Z) : Basis (column X M) X Y := by
  refine ⟨?_,ny,chart_free a b nx fresh reg⟩
  rw [a.length_eq,b.length_eq,List.length_append,List.length_append,size]

/-- The three charts refer to distinct names for copied dummies.
X is the old chart, Y the pivoted chart, and B' ++ W ++ E ++ J the
alternative chart in which only pre-existing dummy pairs are exchanged. -/
structure Labels (B N B' N' D E U W J T H L Z : List V) : Prop where
  old : B.Perm (H++L)
  new : B'.Perm (H++Z)
  live : (B'++N').Perm (B++N)
  inside : Z ⊆ N
  before : ((B++(D++U))++J).Nodup
  columns : (E++W).Nodup
  after : ((B'++(D++T))++W).Nodup
  alt : ((B'++W)++(E++J)).Nodup
  sep : ∀ j ∈ N++(E++W), j ∉ (B++(D++U))++J
  paired : U.length = W.length
  fresh : ∀ t ∈ T, t ∉ (B++(D++U))++J

omit [DecidableEq V] in
theorem swap (a b c d : List V) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  rw [List.append_assoc,List.append_assoc a c,←List.append_assoc b c d,←List.append_assoc c b d]
  exact (List.perm_append_comm.append_right d).append_left a

omit [DecidableEq V] in
theorem spin (a b c : List V) :
    ((a++b)++c).Perm ((a++c)++b) := by
  rw [List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left a

omit [DecidableEq V] in
theorem group (a b c d : List V) :
    ((a++b)++(c++d)).Perm ((a++d)++(b++c)) := by
  rw [List.append_assoc,← List.append_assoc b c d,← List.append_assoc]
  exact spin _ _ _

variable {B N B' N' U W J T : List V} (s : Labels B N B' N' D E U W J T H L Z)
  {A : R → V → F} {rs : List R} {K : V → V → F}

include s

omit [DecidableEq V] in
theorem split_before :
    ((B++(D++U))++J).Perm ((H++D)++((L++U)++J)) := by
  rw [←List.append_assoc (H++D)]
  exact ((s.old.append_right _).trans (swap H L D U)).append_right _

omit [DecidableEq V] in
theorem split_after :
    ((B'++(D++T))++W).Perm ((H++D)++((Z++W)++T)) := by
  apply List.Perm.trans (((s.new.append_right _).trans (swap H Z D T)).append_right W)
  rw [List.append_assoc (H++D)]
  exact (spin Z T W).append_left _

omit [DecidableEq V] in
theorem alt_before :
    ((B++(D++U))++J).Perm ((H++J)++((L++U)++D)) := by
  apply List.Perm.trans ((s.old.append List.perm_append_comm).append_right J)
  rw [List.append_assoc H L, List.append_assoc L U]
  exact spin H (L++(U++D)) J

omit [DecidableEq V] in
theorem alt_after :
    ((B'++W)++(E++J)).Perm ((H++J)++((Z++W)++E)) := by
  apply List.Perm.trans ((s.new.append_right W).append_right (E++J))
  rw [List.append_assoc H Z]
  exact group H (Z++W) E J

omit [DecidableEq V] in
theorem balanced (bal : (L++U).length = (Z++W).length)
    (big : ((L++U)++J).length = ((Z++W)++T).length) :
    B'.length = B.length ∧ T.length = J.length := by
  have a := s.paired
  have b := s.old.length_eq
  have c := s.new.length_eq
  simp only [List.length_append] at bal big b c
  omega

theorem alternative (ghost : Untouched M (L++U) (Z++W) D E)
    (base : Free M (L++U) (Z++W)) (bal : (L++U).length = (Z++W).length) :
    Basis (column ((B++(D++U))++J) M) ((B++(D++U))++J) ((B'++W)++(E++J)) := by
  obtain ⟨de,whole⟩ := extend ghost base
  apply chart_basis (alt_before s) (alt_after s) s.before s.alt _ _ whole
  · simp only [List.length_append] at bal ⊢; omega
  · intro x hx
    apply s.sep
    rcases List.mem_append.mp hx with h|h
    · rcases List.mem_append.mp h with h|h
      · exact List.mem_append.mpr (.inl (s.inside h))
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))

theorem survives (ghost : Untouched M (L++U) (Z++W) D E)
    (base : Free M (L++U) (Z++W)) (bal : (L++U).length = (Z++W).length)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G) :
    Free G (D++T) (E++J) :=
  complement hp (spin B' (D++T) W) (fun _ h => List.mem_append.mpr (.inr h))
    (alternative s ghost base bal)

omit [DecidableEq V] in
theorem outside (x : V) (hx : x ∈ (Z++W)++T) :
    x ∉ (B++(D++U))++J := by
  rcases List.mem_append.mp hx with h|h
  · apply s.sep
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (.inl (s.inside h))
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
  · exact s.fresh x h

theorem preserved (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K)
    (ghost : Untouched M (L++U) (Z++W) D E)
    (base : Free M (L++U) (Z++W)) (bal : (L++U).length = (Z++W).length)
    (full : Free M ((L++U)++J) ((Z++W)++T)) (big : ((L++U)++J).length = ((Z++W)++T).length) :
    ∃ G, (∀ S, Product ((B++(D++U))++J) ((B'++(D++T))++W) S M G) ∧
      Basis A rs B' ∧ ∃ L', Represents A rs B' N' (D++T) (E++J) G L' := by
  obtain ⟨G,hG⟩ := pivot_exists (split_before s) (split_after s)
    s.before s.after big (outside s) full
  have de := (extend ghost base).1
  obtain ⟨size,tj⟩ := balanced s bal big
  have nd := (List.nodup_append.mp (List.nodup_append.mp s.after).1).1
  have nd' := (List.nodup_append.mp s.alt).2.1
  have e₁ : (D++U).length = (E++W).length := by
    rw [List.length_append,List.length_append,de,s.paired]
  have e₂ : (D++T).length = (E++J).length := by
    rw [List.length_append,List.length_append,de,tj]
  refine ⟨G,hG,?_⟩
  exact augment_basis old rep s.before s.columns e₁ s.sep s.live nd
    (size.trans old.1) (hG _) nd' e₂ (survives s ghost base bal (hG _))

#print axioms reorder
#print axioms attach
#print axioms subset_protected
#print axioms deepest
#print axioms pre_peel
#print axioms extend
#print axioms complement
#print axioms chart_basis
#print axioms swap
#print axioms spin
#print axioms group
#print axioms split_before
#print axioms split_after
#print axioms alt_before
#print axioms alt_after
#print axioms balanced
#print axioms alternative
#print axioms survives
#print axioms outside
#print axioms preserved
end ParityPeel
