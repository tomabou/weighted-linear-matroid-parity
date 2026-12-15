import WordBasisTable
/-! Place the launch weights in primary-only high labels before
clearing the low primary cells. No launch-weight backup is assumed. -/
namespace WordRAM.Native.Basis
open WordGram Ordinary ParityCode Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {b r m w i j d k t u n p a K : Nat} {ρ : Env b} {h g : Mem b}
  {x y z : Int}

variable {L : Nat→Int} {s : Nat}

def mainStore (s : Nat) (L : Nat→Int) (i : Nat) : Int :=
  if i<s then 0 else L (i-s)

def highCell := Cmd.store .digit .zero (.add (.reg .outer) (.reg .old)) .zero
  (.load .digit (.reg .old) .zero .zero)
def clearCell := Cmd.store .digit .zero (.reg .old) .zero .zero
def primary := Cmd.both (.loop .old (.reg .terms) highCell) (.loop .old (.reg .outer) clearCell)

def away (h g : Mem b) (s n : Nat) :=
  ∀(c : Bank) (p i j : Nat), Small b p → Small b i → Small b j →
    (c≠.digit ∨ p≠0 ∨ i<s ∨ s+n≤i ∨ j≠0) → get g c p i j=get h c p i j

structure Sent (h g : Mem b) (s n : Nat) (L : Nat→Int) : Prop where
  keep : away h g s n
  data : ∀j<n,get g .digit 0 (s+j) 0=L j

theorem send (num : atReg ρ .terms n) (beginAt : atReg ρ .outer s)
    (width : Small b (s+n)) (lo : 0<s)
    (old : ∀j<n,get h .digit j 0 0 = L j) :
    ∃g, Exec h ρ (.loop .old (.reg .terms) highCell) g (4+n*(10+3)) ∧ Sent h g s n L := by
  refine loop (fun i y=>Sent h y s i L) num
    ⟨fun _ _ _ _ _ _ _ _=>rfl,fun _ e=>False.elim (by omega)⟩ ?_
  intro i hi y p
  have pos := width.down (show s+i≤s+n by omega)
  have si := num.small.down (Nat.le_of_lt hi)
  have e : get y .digit i 0 0=L i :=
    (p.keep _ _ _ _ si small_zero small_zero (by omega)).trans (old i hi)
  have fit : Fits b (L i) := by rw [←e];exact (y _ _ _ _).property
  have row := one_bound (ρ:=ρ) (i:=.old) si
  have src : Eval y (bind ρ .old i) (.load .digit (.reg .old) .zero .zero) (L i) 4 := by
    rw [←e];exact .load (var_read row) zero_read zero_read
  have addr : Eval y (bind ρ .old i) (.add (.reg .outer) (.reg .old)) ((s+i : Nat) : Int) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (one_saved beginAt (by decide))) (var_read row)
      (by rw [←Int.natCast_add];exact nat_fits pos)
  refine ⟨_,.store zero_read addr zero_read src,?_,?_⟩
  · intro c a j d sa sj sd ne
    rw [read_put _ _ _ sa sj sd _ _ _ fit,ite_eq_right (by grind)]
    exact p.keep _ _ _ _ sa sj sd (by grind)
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · rw [read_put _ _ _ small_zero (width.down (by omega)) small_zero _ _ _ fit,
      ite_eq_right (by omega)]
    exact p.data j lt
  exact written small_zero pos small_zero fit

theorem wipe (beginAt : atReg ρ .outer s) :
    ∃g, Exec h ρ (.loop .old (.reg .outer) clearCell) g (4+s*(5+3)) ∧
      away h g 0 s ∧ ∀i<s,get g .digit 0 i 0=0 := by
  refine loop (fun j y=>away h y 0 j ∧ ∀i<j,get y .digit 0 i 0=0) beginAt
    ⟨fun _ _ _ _ _ _ _ _=>rfl,fun _ e=>False.elim (by omega)⟩ ?_
  intro i hi y p
  have si := beginAt.small.down (Nat.le_of_lt hi)
  have row := one_bound (ρ:=ρ) (i:=.old) si
  refine ⟨_,.store zero_read (var_read row) zero_read .zero,?_,?_⟩
  · intro c a j d sa sj sd ne
    rw [read_put _ _ _ sa sj sd _ _ _ fits_zero,ite_eq_right (by grind)]
    exact p.1 _ _ _ _ sa sj sd (by grind)
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · rw [read_put _ _ _ small_zero (si.down (Nat.le_of_lt lt)) small_zero _ _ _ fits_zero,
      ite_eq_right (by omega)]
    exact p.2 j lt
  exact written small_zero si small_zero fits_zero

def primaryFee (s n : Nat) := 4+n*(10+3)+(4+s*(5+3))

theorem primary_ok (num : atReg ρ .terms n) (beginAt : atReg ρ .outer s)
    (width : Small b (s+n)) (lo : 0<s)
    (old : ∀j<n,get h .digit j 0 0 = L j) :
    ∃g, Exec h ρ primary g (primaryFee s n) ∧ away h g 0 (s+n) ∧
      ∀i<s+n,get g .digit 0 i 0=mainStore s L i := by
  obtain ⟨A,r,a⟩ := send num beginAt width lo old
  obtain ⟨B,t,b,e⟩ := wipe (h:=A) beginAt
  refine ⟨B,.both r t,?_,?_⟩
  · intro c x y z sx sy sz ne
    exact (b _ _ _ _ sx sy sz (by grind)).trans (a.keep _ _ _ _ sx sy sz (by grind))
  intro i lt
  unfold mainStore
  split
  · exact e i (by assumption)
  rw [b _ _ _ _ small_zero (width.down (Nat.le_of_lt lt)) small_zero (by omega)]
  have eq := a.data (i-s) (by omega)
  rw [show s+(i-s)=i by omega] at eq
  exact eq

def array (r w : Nat) : Store := fun i c =>
  if c.1<r ∧ c.2<w then vector w i c else 0

theorem lim (ht : t<r) (hd : d<w) : addr w (t,d)≤r*w := by
  have v := Nat.mul_le_mul_right w ht
  rw [Nat.succ_mul] at v
  unfold addr;dsimp only;omega

theorem zero (r w : Nat) (c : Coord) : array r w 0 c=0 := by
  simp [array,vector,addr]

theorem padded (room : r*w+1≤s) (c : Coord) : array r w (s+i) c=0 := by
  unfold array
  split
  · rename_i h
    have bound : addr w c≤r*w := lim h.1 h.2
    exact ite_eq_right (by omega)
  rfl

theorem basis (ht : t<r) (hd : d<w) (c : Coord) :
    array r w (addr w (t,d)) c=(if c=(t,d) then 1 else 0) := by
  obtain ⟨a,j⟩ := c
  by_cases hit : (a,j)=(t,d)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj hit
    simp [array,vector,ht,hd]
  rw [ite_eq_right hit]
  simp only [array,vector]
  split
  · rename_i h
    apply ite_eq_right
    unfold addr;dsimp only
    have sep (x y : Nat) (p : x<y) : x*w+w≤y*w := by
      rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ p
    rcases Nat.lt_trichotomy t a with lt|e|gt
    · have := sep _ _ lt;omega
    · subst a;have : j≠d := by grind
      omega
    have := sep _ _ gt;omega
  rfl

theorem transfer (tab : Table h (vector w) m r w) : Table h (array r w) m r w := by
  refine ⟨?_,?_⟩
  · intro t ht i hi d hd
    rw [tab.digits t ht i hi d hd];simp [array,ht,hd]
  intro t ht i hi j hj
  rw [tab.matrix t ht i hi j hj]
  suffices ∀ds : List Nat, (∀d∈ds,d<w) →
      dot (vector w i) (vector w j) (ds.map (fun d=>(t,d))) =
      dot (array r w i) (array r w j) (ds.map (fun d=>(t,d))) from
    this _ (fun _ q=>List.mem_range.mp q)
  intro ds
  induction ds with
  | nil => exact fun _=>rfl
  | cons d ds ih =>
    intro all
    rw [List.map_cons,dot.eq_2,dot.eq_2,ih (fun l ml=>all l (List.mem_cons_of_mem _ ml))]
    have hd:=all d List.mem_cons_self
    simp [array,ht,hd]

#print axioms primary_ok
#print axioms transfer
end WordRAM.Native.Basis
