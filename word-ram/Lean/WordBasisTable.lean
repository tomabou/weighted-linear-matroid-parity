import WordBasisRow
/-! Every cell of the physical initial Gram matrix. The whole
program is fixed; only addresses and loop bounds vary. -/
namespace WordRAM.Native.Basis
open WordGram Ordinary ParityCode Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {b r m w i j d k t u n p a K : Nat} {ρ : Env b} {h g : Mem b}
  {x y z : Int}

theorem loop {it idx : Reg} {c : Cmd} (invariant : Nat→Mem b→Prop)
    (num : atReg ρ idx n) (start : invariant 0 h)
    (extend : ∀ i, i<n → ∀y, invariant i y →
      ∃g, Exec y (bind ρ it i) c g k ∧ invariant (i+1) g) :
    ∃g, Exec h ρ (.loop it (.reg idx) c) g (4+n*(k+3)) ∧ invariant n g := by
  have build (a : Nat) (le : a≤n) :
      ∃g, Steps h ρ it c a g (1+a*(k+3)) ∧ invariant a g := by
    induction a with
    | zero => rw [Nat.zero_mul];exact ⟨_,.start,start⟩
    | succ i ih =>
      obtain ⟨y,t,o⟩ := ih (by omega)
      obtain ⟨g,e,q⟩ := extend i le _ o
      rw [Nat.succ_mul,show 1+(i*(k+3)+(k+3))=1+i*(k+3)+k+3 by omega]
      exact ⟨_,.step t (num.small.down (by omega)) e,q⟩
  obtain ⟨g,s,v⟩ := build n (Nat.le_refl _)
  rw [show 4+n*(k+3)=1+(1+n*(k+3))+2 by omega]
  exact ⟨_,.loop (var_read num) s,v⟩

structure Span (h g : Mem b) (a : Bank) (t i n : Nat) (v : Nat→Int) : Prop where
  keep : ∀(c : Bank) (p q j : Nat), Small b p → Small b q → Small b j →
    (c≠a ∨ p≠t ∨ q≠i ∨ n≤j) → get g c p q j=get h c p q j
  data : ∀j<n,get g a t i j=v j

theorem tabulate {it idx : Reg} {c : Cmd} {a : Bank} (v : Nat→Int)
    (num : atReg ρ idx n) (st : Small b t) (si : Small b i)
    (set : ∀j<n,∀g,Exec g (bind ρ it j) c (put g a t i j (v j)) k)
    (size : ∀j<n,Fits b (v j)) :
    ∃g, Exec h ρ (.loop it (.reg idx) c) g (4+n*(k+3)) ∧ Span h g a t i n v := by
  refine loop (fun j g => Span h g a t i j v) num
    ⟨fun _ _ _ _ _ _ _ _=>rfl,fun _ l=>False.elim (by omega)⟩ ?_
  intro j lj y prev
  have sj := num.small.down (Nat.le_of_lt lj)
  have good := size j lj
  refine ⟨_,set j lj y,?_,?_⟩
  · intro c p q l sp sq sl ne
    rw [read_put _ _ _ sp sq sl _ _ _ good,ite_eq_right (by grind)]
    exact prev.keep _ _ _ _ sp sq sl (by grind)
  intro l le
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|eq
  · rw [read_put _ _ _ st si (sj.down (Nat.le_of_lt lt)) _ _ _ good,ite_eq_right (by omega)]
    exact prev.data _ lt
  subst l;exact written st si sj good

structure Row (h g : Mem b) (m w t i : Nat) : Prop where
  keep : ∀(c : Bank) (p q j : Nat), Small b p → Small b q → Small b j →
    ((c≠.digit ∧ c≠.gram) ∨ p≠t ∨ q≠i) → get g c p q j=get h c p q j
  digits : ∀d<w,get g .digit t i d=vector w i (t,d)
  grams : ∀j<m,get g .gram t i j=gram (vector w) (cells w t) i j

def lineFee (m w : Nat) := 4+w*(17+3)+(4+m*(5+3)+(3+(4+w*18)+1))

theorem write (plan : Plan ρ m r w) (blk : atReg ρ .blk t) (ht : t<r)
    (row : atReg ρ .old i) : ∃g,Exec h ρ line g (lineFee m w) ∧ Row h g m w t i := by
  obtain ⟨A,da,ra⟩ := tabulate (k:=17) (h:=h) (a:=.digit) (it:=.dig) (c:=digit)
    (fun d => vector w i (t,d)) plan.width blk.small row.small
    (fun d hd _ => digit_ok (plan.bind (by decide)) (one_saved blk (by decide))
      (one_saved row (by decide)) (one_bound (plan.width.small.down (Nat.le_of_lt hd))) ht hd)
    (fun d _ => by unfold vector;split;exact plan.one.fit;exact fits_zero)
  obtain ⟨B,db,rb⟩ := tabulate (k:=5) (h:=A) (a:=.gram) (it:=.tj) (c:=clear)
    (fun _ => 0) plan.labels blk.small row.small
    (fun j hj _ => .store (var_read (one_saved blk (by decide)))
      (var_read (one_saved row (by decide))) (var_read (one_bound
        (plan.labels.small.down (Nat.le_of_lt hj)))) .zero)
    (fun _ _ => fits_zero)
  have fit : Fits b (mass w t i w) := plan.width.small.down (absMass ..)
  refine ⟨_,.both da (.both db (stamp_ok plan blk row ht)),?_,?_,?_⟩
  · intro c p q j sp sq sj gap
    rw [read_put _ _ _ sp sq sj _ _ _ fit,ite_eq_right (by grind)]
    exact (rb.keep _ _ _ _ sp sq sj (by grind)).trans (ra.keep _ _ _ _ sp sq sj (by grind))
  · intro d hd
    have sd := plan.width.small.down (Nat.le_of_lt hd)
    rw [read_put _ _ _ blk.small row.small sd _ _ _ fit,ite_eq_right (by simp)]
    exact (rb.keep _ _ _ _ blk.small row.small sd (by simp)).trans (ra.data d hd)
  intro j hj
  by_cases e : i=j
  · subst j;exact written blk.small row.small row.small fit
  rw [read_put _ _ _ blk.small row.small (plan.labels.small.down (Nat.le_of_lt hj)) _ _ _ fit,
    ite_eq_right (by omega),rb.data _ hj,disjoint e]

def panelFee (m w : Nat) := 4+m*(lineFee m w+3)
def initFee (r m w : Nat) := 4+r*(panelFee m w+3)

structure Slab (h g : Mem b) (m w t n : Nat) : Prop where
  keep : ∀(c : Bank) (p q j : Nat), Small b p → Small b q → Small b j →
    ((c≠.digit ∧ c≠.gram) ∨ p≠t ∨ n≤q) → get g c p q j=get h c p q j
  digits : ∀i<n,∀d<w,get g .digit t i d=vector w i (t,d)
  grams : ∀i<n,∀j<m,get g .gram t i j=gram (vector w) (cells w t) i j

theorem panel_ok (plan : Plan ρ m r w) (blk : atReg ρ .blk t) (ht : t<r) :
    ∃g,Exec h ρ panel g (panelFee m w) ∧ Slab h g m w t m := by
  refine loop (fun j g=>Slab h g m w t j) plan.labels
    ⟨fun _ _ _ _ _ _ _ _=>rfl,fun _ l=>False.elim (by omega),fun _ l=>False.elim (by omega)⟩ ?_
  intro i hi y prev
  have si := plan.labels.small.down (Nat.le_of_lt hi)
  obtain ⟨g,e,z⟩ := write (h:=y) (plan.bind (j:=.old) (by decide))
    (one_saved blk (by decide)) ht (one_bound si)
  refine ⟨g,e,?_,?_,?_⟩
  · intro c p q j sp sq sj gap
    exact (z.keep _ _ _ _ sp sq sj (by grind)).trans (prev.keep _ _ _ _ sp sq sj (by grind))
  · intro l lt d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with u|rfl
    · exact (z.keep _ _ _ _ blk.small (si.down (Nat.le_of_lt u))
        (plan.width.small.down (Nat.le_of_lt hd)) (by omega)).trans (prev.digits _ u _ hd)
    exact z.digits _ hd
  intro l lt j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with u|rfl
  · exact (z.keep _ _ _ _ blk.small (si.down (Nat.le_of_lt u))
      (plan.labels.small.down (Nat.le_of_lt hj)) (by omega)).trans (prev.grams _ u _ hj)
  exact z.grams _ hj

structure Initialized (h g : Mem b) (m r w : Nat) : Prop where
  keep : ∀(c : Bank) (p q j : Nat), Small b p → Small b q → Small b j →
    ((c≠.digit ∧ c≠.gram) ∨ r≤p) → get g c p q j=get h c p q j
  table : Table g (vector w) m r w

theorem init_ok (plan : Plan ρ m r w) :
    ∃g,Exec h ρ init g (initFee r m w) ∧ Initialized h g m r w := by
  refine loop (fun j g=>Initialized h g m j w) plan.blocks
    ⟨fun _ _ _ _ _ _ _ _=>rfl,fun _ l=>False.elim (by omega),fun _ l=>False.elim (by omega)⟩ ?_
  intro t lt y prev
  have st := plan.blocks.small.down (Nat.le_of_lt lt)
  obtain ⟨g,e,z⟩ := panel_ok (h:=y) (plan.bind (j:=.blk) (by decide)) (one_bound st) lt
  refine ⟨g,e,?_,?_,?_⟩
  · intro c p q j sp sq sj gap
    exact (z.keep _ _ _ _ sp sq sj (by grind)).trans (prev.keep _ _ _ _ sp sq sj (by grind))
  · intro l hl i hi d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with u|rfl
    · exact (z.keep _ _ _ _ (st.down (Nat.le_of_lt u)) (plan.labels.small.down (Nat.le_of_lt hi))
        (plan.width.small.down (Nat.le_of_lt hd)) (by omega)).trans (prev.table.digits l u i hi d hd)
    exact z.digits _ hi _ hd
  intro l hl i hi j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with u|rfl
  · exact (z.keep _ _ _ _ (st.down (Nat.le_of_lt u)) (plan.labels.small.down (Nat.le_of_lt hi))
      (plan.labels.small.down (Nat.le_of_lt hj)) (by omega)).trans (prev.table.matrix l u i hi j hj)
  exact z.grams _ hi _ hj

theorem cost (r m w : Nat) : initFee r m w = 4+r*(7+m*(19+38*w+8*m)) := by
  have eq : lineFee m w+3=19+38*w+8*m := by unfold lineFee;omega
  rw [initFee,panelFee,eq]
  congr 2
  omega

#print axioms init_ok
end WordRAM.Native.Basis
