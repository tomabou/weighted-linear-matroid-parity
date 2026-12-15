import ParityFinish

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An ordinary basis initializer by greedy column pivots in increasing
endpoint cost. Row full rank is propagated as independence of the
columns of the transpose, even on a rectangular Schur complement.
-/
namespace ParityInit
open Lean.Grind ParityBridge ParityRank ParityProjection ParityBud ParityInsert
  ParityConverse ParityEnumerate
variable {V F P : Type} [Field F] {A : V → V → F} {rs xs B : List V}
  {d t : V} {cost : V → P}

structure Table (V F : Type) where
  B : List V
  N : List V
  M : V → V → F

structure Valid [LE P] (A : V → V → F) (rs xs : List V) (cost : V → P)
    (q : Table V F) : Prop where
  part : xs.Perm (q.B++q.N)
  basis : Basis A rs q.B
  rep : Represents A rs q.B q.N [] [] q.M (fun _ _ => 0)
  panel : ∀ i j, q.M i j ≠ 0 → i ∈ q.B ∧ j ∈ q.N
  df2 : ∀ i j, q.M i j ≠ 0 → cost i ≤ cost j

variable [DecidableEq V]

theorem rankFromBasis (hr : rs.Nodup) (sub : B ⊆ xs) (h : Basis A rs B) :
    Free (turn A) xs rs :=
  fun v zero => ParityInsertAug.transpose_free hr h.2.1 h.1.symm
    (show Free A rs B from h.2.2) v (fun i hi => zero i (sub hi))

theorem shrink (hr : rs.Nodup) (rank : Free (turn A) xs rs)
    (ht : t ∈ rs) (hd : d ∈ xs) (hp : A t d ≠ 0) :
    Free (turn (schur A t d)) (xs.erase d) (rs.erase t) := by
  have eq : turn (schur A t d) = schur (turn A) d t := by
    funext i j
    simp only [turn,schur,Field.div_eq_mul_inv]
    grind
  rw [eq]
  apply shrink_free (show turn A d t ≠ 0 from hp) (hr.not_mem_erase)
  exact ParityPeel.reorder rank (List.perm_cons_erase hd) (List.perm_cons_erase ht)

theorem pivotExists (hr : rs.Nodup) (rank : Free (turn A) xs rs) (ht : t ∈ rs) :
    ∃ d ∈ xs, A t d ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have eq : ∀ d ∈ xs, A t d = 0 := fun d hd =>
    Classical.byContradiction (fun hn => h ⟨d,hd,hn⟩)
  have fail := rank (fun y => if y = t then 1 else 0)
    (fun i hi => (dot_pivot (turn A) rs hr t ht i).trans (eq i hi)) t ht
  exact Field.zero_ne_one (by simpa using fail.symm)

def extend (A : V → V → F) (t d : V) (q : Table V F) : Table V F :=
  let c := fun i j => augment A t d q.B (fun z => q.M z j) (A t j) i
  ⟨d::q.B,q.N,ParityPeelMixed.pad (d::q.B) q.N c⟩

variable [LE P] {q : Table V F}

omit [DecidableEq V] in
theorem relation (h : Valid A rs xs cost q) (i : V) (hi : i ∈ rs)
    (j : V) (hj : j ∈ q.N) : mv A q.B (fun z => q.M z j) i = A i j := by
  have e := h.rep.real i hi j hj
  apply Eq.trans _ e
  apply mv_congr
  intro z _
  change q.M z j = q.M z j - 0
  grind

theorem recovered (hp : A t d ≠ 0)
    (h : Valid (schur A t d) (rs.erase t) (xs.erase d) cost q)
    (fresh : d ∉ q.B) (i : V) (hi : i ∈ rs) (j : V) (hj : j ∈ q.N) :
    mv A (d::q.B) (fun z => (extend A t d q).M z j) i = A i j := by
  let v := fun z => q.M z j
  let c := augment A t d q.B v (A t j)
  have a : mv A (d::q.B) (fun z => (extend A t d q).M z j) i = mv A (d::q.B) c i := by
    apply mv_congr
    intro z hz
    exact if_pos ⟨hz,hj⟩
  rw [a]
  have b : mv A (d::q.B) c t = A t j := solve_aug hp fresh v (A t j)
  by_cases e : i = t
  · exact e.symm ▸ b
  have he : i ∈ rs.erase t := (List.mem_erase_of_ne e).mpr hi
  have small : mv (schur A t d) q.B c i = schur A t d i j :=
    (mv_congr _ _ _ (fun _ hm => restrict_aug _ _ v _ fresh hm)).trans
       (relation h i he j hj)
  rw [(reduce_mv _ _ _ _ _ _).resolve_right hp,b,schur] at small
  grind

theorem step (ht : t ∈ rs) (hd : d ∈ xs) (hp : A t d ≠ 0)
    (hx : xs.Nodup)
    (least : ∀ i ∈ rs, ∀ j ∈ xs, A i j ≠ 0 → cost d ≤ cost j)
    (h : Valid (schur A t d) (rs.erase t) (xs.erase d) cost q) :
    Valid A rs xs cost (extend A t d q) := by
  have part : xs.Perm ((d::q.B)++q.N) :=
    (List.perm_cons_erase hd).trans (h.part.cons _)
  have nd := (List.nodup_append.mp (part.nodup_iff.mp hx)).1
  have fresh := (List.nodup_cons.mp nd).1
  have panel : ∀ i j, (extend A t d q).M i j ≠ 0 → i ∈ d::q.B ∧ j ∈ q.N := by
    intro i j hn
    by_cases e : i ∈ d::q.B ∧ j ∈ q.N
    · exact e
    · exact False.elim (hn (if_neg e))
  refine ⟨part,⟨?_,nd,?_⟩,⟨by intro _ _ _ hi; contradiction,by simp [extend],?_⟩,panel,?_⟩
  · have m := h.basis.1
    rw [List.length_erase_of_mem ht] at m
    have := List.length_pos_of_mem ht
    change (d::q.B).length = rs.length
    rw [List.length_cons]; omega
  · have ker : Free A (t::rs.erase t) (d::q.B) := enlarge_free hp h.basis.2.2
    exact ParityPeel.reorder ker (List.perm_cons_erase ht).symm (List.Perm.refl _)
  · intro i hi j hj
    apply Eq.trans _ (recovered hp h fresh i hi j hj)
    apply mv_congr
    intro z _
    change (extend A t d q).M z j - 0 = (extend A t d q).M z j
    grind
  · intro i j hn
    obtain ⟨hi,hj⟩ := panel i j hn
    have jm := part.mem_iff.mpr (List.mem_append.mpr (.inr hj))
    have nz : augment A t d q.B (fun z => q.M z j) (A t j) i ≠ 0 := by
      simpa only [extend,ParityPeelMixed.pad,if_pos (And.intro hi hj)] using hn
    rcases List.mem_cons.mp hi with rfl|m
    · by_cases ok : ∃ r ∈ rs, A r j ≠ 0
      · obtain ⟨r,hr,e⟩ := ok
        exact least r hr j jm e
      have zeros : ∀ r ∈ rs, A r j = 0 := fun r hr =>
        Classical.byContradiction (fun hz => ok ⟨r,hr,hz⟩)
      have col : ∀ z ∈ q.B, q.M z j = 0 := by
        apply h.basis.2.2 (fun z => q.M z j)
        intro r hr
        rw [relation h r hr j hj,schur,zeros r (List.mem_of_mem_erase hr),
          zeros _ ht,Field.div_eq_mul_inv]; grind
      have sum : mv A q.B (fun z => q.M z j) t = 0 :=
        zero_lin _ _ (by intro z hz; dsimp only; rw [col _ hz]; grind)
      rw [augment,if_pos rfl,sum,zeros _ ht,Field.div_eq_mul_inv] at nz
      grind
    · rw [restrict_aug _ _ _ _ fresh m] at nz
      exact h.df2 _ _ nz

def initial (xs : List V) : Table V F := ⟨[],xs,fun _ _ => 0⟩

omit [DecidableEq V] in
theorem empty (A : V → V → F) (xs : List V) (cost : V → P) : Valid A [] xs cost (initial xs) := by
  refine ⟨.refl _,⟨rfl,.nil,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;> simp [initial,independent,Free]

variable [DecidableEq F] [DecidableLE P]
def select (A : V → V → F) (rs xs : List V) (cost : V → P) :=
  best (fun e : V × V => decide (A e.1 e.2 ≠ 0)) (fun e => cost e.2)
    (rs.flatMap fun i => xs.map fun j => (i,j))

def loop (cost : V → P) : Nat → (V → V → F) → List V → List V → Option (Table V F)
  | 0, _, [], xs => some (initial xs)
  | 0, _, _::_, _ => none
  | n+1, A, rs, xs => do
    let (t,d) ← select A rs xs cost
    let q ← loop cost n (schur A t d) (rs.erase t) (xs.erase d)
    return extend A t d q

def greedy (A : V → V → F) (rs xs : List V) (cost : V → P) :=
  loop cost rs.length A rs xs

variable [Std.IsLinearOrder P]

omit [DecidableEq V] in
theorem chosen (ht : t ∈ rs) (hd : d ∈ xs) (hp : A t d ≠ 0) (cost : V → P) :
    ∃ i ∈ rs, ∃ j ∈ xs, select A rs xs cost = some (i,j) ∧ A i j ≠ 0 ∧
      ∀ a ∈ rs, ∀ b ∈ xs, A a b ≠ 0 → cost j ≤ cost b := by
  have h := best_spec (fun e : V × V => decide (A e.1 e.2 ≠ 0)) (fun e => cost e.2)
    (rs.flatMap fun i => xs.map fun j => (i,j))
  change BestSpec _ _ _ (select A rs xs cost) at h
  cases e : select A rs xs cost with
  | none =>
    rw [e] at h
    exact False.elim (h (t,d) (by simp [ht,hd]) (_root_.decide_eq_true hp))
  | some p =>
    obtain ⟨r,c⟩ := p
    rw [e] at h
    obtain ⟨mem,nz,min⟩ := h
    have m : r ∈ rs ∧ c ∈ xs := by simpa using mem
    exact ⟨r,m.1,c,m.2,rfl,_root_.of_decide_eq_true nz,
      fun a ha b hb hn => min (a,b) (by simp [ha,hb]) (_root_.decide_eq_true hn)⟩

theorem run (hr : rs.Nodup) (hx : xs.Nodup) (rank : Free (turn A) xs rs)
    (cost : V → P) (n : Nat) (size : rs.length = n) :
    ∃ q, loop cost n A rs xs = some q ∧ Valid A rs xs cost q := by
  induction n generalizing A rs xs with
  | zero =>
    have e := List.length_eq_zero_iff.mp size
    subst rs
    exact ⟨initial xs,rfl,empty _ _ _⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ : ∃ t, t ∈ rs := by
      cases rs with
      | nil => simp at size
      | cons t ts => exact ⟨t,List.mem_cons_self⟩
    obtain ⟨d,hd,hp⟩ := pivotExists hr rank ht
    obtain ⟨i,hi,j,hj,take,nz,least⟩ := chosen ht hd hp cost
    obtain ⟨q,eq,h⟩ := ih (hr.erase i) (hx.erase j) (shrink hr rank hi hj nz)
      (by rw [List.length_erase_of_mem hi,size]; rfl)
    exact ⟨_,by simp [loop,take,eq],step hi hj nz hx least h⟩

theorem start (hr : rs.Nodup) (hx : xs.Nodup) (sub : B ⊆ xs)
    (h : Basis A rs B) (cost : V → P) :
    ∃ q, greedy A rs xs cost = some q ∧ Valid A rs xs cost q :=
  run hr hx (rankFromBasis hr sub h) cost _ rfl

#print axioms rankFromBasis
#print axioms shrink
#print axioms pivotExists
#print axioms relation
#print axioms recovered
#print axioms step
#print axioms empty
#print axioms chosen
#print axioms run
#print axioms start
end ParityInit
