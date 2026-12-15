import WordGaugeClass
/-! Sparse equality classification in three isolated main-memory planes.
Only rank cells (22) and currently touched dictionary addresses (23) are
written. The digit alphabet may include any bounded natural word. -/
namespace WordRAM.GaugeRelocated
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
open GaugeClass (loop)
variable {b m n d i : Nat} {h h' : Mem b} {ρ : Env b}
  {v : Nat→Nat→Nat} {r : Nat→Nat}

def rank : Expr := .load .gram (.reg .seen) (.reg .outer) .zero
def letter : Expr := .load .gram (.reg .blk) (.reg .outer) (.reg .dig)

def init : Cmd := .store .gram (.reg .seen) (.reg .outer) .zero .zero
def mark : Cmd := .store .gram (.reg .hit) rank letter (.reg .outer)
def relabel : Cmd := .store .gram (.reg .seen) (.reg .outer) .zero (.load .gram (.reg .hit) rank letter)
def pass (c : Cmd) : Cmd := .loop .outer (.reg .labels) c
def refineOnce : Cmd := .both (pass mark) (pass relabel)
def build : Cmd := .both (pass init) (.loop .dig (.reg .width) refineOnce)
def cost (m n : Nat) := (4+m*8)+(4+n*((4+m*14+(4+m*17))+3))

theorem loop {i j : Reg} {k c : Nat} {body : Cmd}
    (count : atReg ρ j k) (I : Nat→Mem b→Prop) (base : I 0 h)
    (step : ∀ t<k,∀ u,I t u → ∃ y,Exec u (bind ρ i t) body y c ∧ I (t+1) y) :
    ∃ y,Exec h ρ (.loop i (.reg j) body) y (4+k*(c+3)) ∧ I k y := by
  have aux (s : Nat) (ok : s≤k) : ∃ y,Steps h ρ i body s y (1+s*(c+3)) ∧ I s y := by
    induction s with
    | zero => rw [Nat.zero_mul,Nat.add_zero];exact ⟨_,.start,base⟩
    | succ s ih =>
      obtain ⟨u,p,a⟩ := ih (Nat.le_of_succ_le ok)
      obtain ⟨y,e,r⟩ := step s ok u a
      rw [Nat.succ_mul,show 1+(s*(c+3)+(c+3))=1+s*(c+3)+c+3 by omega]
      exact ⟨_,.step p (count.small.down (Nat.le_of_succ_le ok)) e,r⟩
  obtain ⟨y,p,q⟩ := aux k (Nat.le_refl _)
  rw [show 4+k*(c+3)=1+(1+k*(c+3))+2 by omega]
  exact ⟨_,.loop (var_read count) p,q⟩

/-- Classification owns only the rank and dictionary planes. -/
structure Frame (h g : Mem b) : Prop where
  keep : ∀ a i j k,a≠.gram ∨ (i.val≠22 ∧ i.val≠23) → g a i j k=h a i j k

theorem Frame.refl (h : Mem b) : Frame h h := ⟨fun _ _ _ _ _=>rfl⟩

theorem Frame.trans {g t : Mem b} (a : Frame h g) (c : Frame g t) : Frame h t :=
  ⟨fun bank i j k avoid=>(c.keep bank i j k avoid).trans (a.keep bank i j k avoid)⟩

theorem Frame.put (g : Mem b) {pl i j : Nat} {z : Int} (r : pl=22 ∨ pl=23) :
    Frame g (WordRAM.put g .gram pl i j z) := by
  refine ⟨fun a l j k avoid=>?_⟩
  unfold WordRAM.put
  rw [ite_eq_right]
  rintro ⟨ha,hi,_,_⟩
  rcases avoid with e|e
  · exact e ha
  rcases r with e1|e2
  · exact e.1 (hi.trans e1)
  exact e.2 (hi.trans e2)

structure Input (h : Mem b) (m n : Nat) (v : Nat→Nat→Nat) : Prop where
  rows : Small b m
  cols : Small b n
  symbols : ∀i<m,∀d<n,Small b (v i d)
  read : ∀i<m,∀d<n,get h .gram 20 i d=v i d

theorem Input.keep (s : Input h m n v) {x y t z : Nat}
    (plane : Small b 20) (hz : Small b z) (ne : 20 ≠ x) :
    Input (put h .gram x y t z) m n v := by
  refine { s with read := ?_ }
  intro i lt d le
  rw [read_put _ _ _ plane (s.rows.down (Nat.le_of_lt lt)) (s.cols.down (Nat.le_of_lt le))
    _ _ _ (nat_fits hz),ite_eq_right (fun e=>ne e.2.1),s.read _ lt _ le]

structure Ranks (h : Mem b) (m : Nat) (r : Nat→Nat) : Prop where
  small : ∀i<m,Small b (r i)
  read : ∀i<m,get h .gram 22 i 0 = r i

theorem initRanks (s : Input h m n v) (count : atReg ρ .labels m)
    (bank : atReg ρ .seen 22) :
    ∃ y,Exec h ρ (pass init) y (4+m*8) ∧ Input y m n v ∧ Ranks y m (fun _=>0) ∧ Frame h y := by
  have aux : ∃ y,Exec h ρ (pass init) y (4+m*8) ∧ Input y m n v ∧ Frame h y ∧
      ∀j<m,get y .gram 22 j 0 = (0:Nat) := by
    apply loop (c:=5) count
      (fun k u=>Input u m n v ∧ Frame h u ∧ ∀j<k,get u .gram 22 j 0 = (0:Nat))
      ⟨s,Frame.refl h,by intro j lt;omega⟩
    intro i lt u a
    have si := s.rows.down (Nat.le_of_lt lt)
    refine ⟨_,.store (var_read (one_saved bank (by decide))) (var_read (one_bound si)) zero_read zero_read,
      a.1.keep (bank.small.down (by decide)) small_zero (by decide),a.2.1.trans (Frame.put _ (.inl rfl)),?_⟩
    intro j le
    rw [read_put _ _ _ bank.small (s.rows.down (by omega : j≤m)) small_zero _ _ _
      (nat_fits small_zero)]
    split
    · rfl
    next no => exact a.2.2 j (by grind)
  obtain ⟨y,e,p,fr,q⟩ := aux
  exact ⟨y,e,p,⟨fun _ _=>small_zero,q⟩,fr⟩

def KeyEq (v : Nat→Nat→Nat) (r : Nat→Nat) (d i j : Nat) :=
  r i=r j ∧ v i d=v j d

def Slot (h : Mem b) (v : Nat→Nat→Nat) (r : Nat→Nat) (d i : Nat) :=
  get h .gram 23 (r i) (v i d)

def Tagged (h : Mem b) (v : Nat→Nat→Nat) (r : Nat→Nat) (d k : Nat) :=
  ∀i<k,∃j<k,Slot h v r d i=j ∧ KeyEq v r d i j

theorem markAll (s : Input h m n v) (p : Ranks h m r)
    (count : atReg ρ .labels m) (dig : atReg ρ .dig d) (inside : d<n)
    (readBank : atReg ρ .blk 20) (rankBank : atReg ρ .seen 22) (markBank : atReg ρ .hit 23) :
    ∃ y,Exec h ρ (pass mark) y (4+m*14) ∧ Input y m n v ∧ Ranks y m r ∧ Tagged y v r d m ∧ Frame h y := by
  apply loop (c:=11) count
    (fun k u=>Input u m n v ∧ Ranks u m r ∧ Tagged u v r d k ∧ Frame h u)
    ⟨s,p,by intro j lt;omega,Frame.refl h⟩
  intro i lt u a
  have si := s.rows.down (Nat.le_of_lt lt)
  have elem : atReg (bind ρ .outer i) .outer i := one_bound si
  have rnk : Eval u (bind ρ .outer i) rank (r i) 4 := by
    rw [←a.2.1.read i lt];exact .load (var_read (one_saved rankBank (by decide))) (var_read elem) zero_read
  have ltr : Eval u (bind ρ .outer i) letter (v i d) 4 := by
    rw [←a.1.read i lt d inside]
    exact .load (var_read (one_saved readBank (by decide))) (var_read elem) (var_read (one_saved dig (by decide)))
  refine ⟨_,.store (var_read (one_saved markBank (by decide))) rnk ltr (var_read elem),a.1.keep readBank.small si (by decide),⟨p.small,?_⟩,?_,a.2.2.2.trans (Frame.put _ (.inr rfl))⟩
  · intro j le
    rw [read_put _ _ _ rankBank.small (s.rows.down (Nat.le_of_lt le)) small_zero 23 (r i) (v i d)
      (nat_fits si)]
    rw [ite_eq_right (fun e=>(by decide : 22≠23) e.2.1),a.2.1.read _ le]
  intro j le
  have jm : j<m := by omega
  unfold Slot
  rw [read_put _ _ _ markBank.small (p.small j jm) (s.symbols j jm d inside) _ _ _ (nat_fits si)]
  split
  next eq => exact ⟨i,by omega,rfl,eq.2.2.1,eq.2.2.2⟩
  next no =>
    have ji : j<i := by
      by_cases e : j=i
      · subst j;exact False.elim (no ⟨rfl,rfl,rfl,rfl⟩)
      omega
    obtain ⟨l,il,e,z⟩ := a.2.2.1 j ji
    exact ⟨l,by omega,e,z⟩

theorem Tagged.winner (s : Tagged h v r d m) :
    ∃ w : Nat → Nat,(∀ i<m,w i<m) ∧ (∀i<m,Slot h v r d i=w i) ∧
      (∀i<m,∀j<m,w i=w j ↔ KeyEq v r d i j) := by
  let w := fun i=>(Slot h v r d i).toNat
  have valid (i : Nat) (lt : i<m) : w i<m ∧ Slot h v r d i=w i ∧ KeyEq v r d i (w i) := by
    obtain ⟨j,jm,eq,key⟩ := s i lt
    have e : w i = j := by simp [w,eq]
    rw [e];exact ⟨jm,eq,key⟩
  refine ⟨w,fun i lt=>(valid i lt).1,fun i lt=>(valid i lt).2.1,?_⟩
  intro i im j jm
  constructor
  · intro eq
    have a := (valid i im).2.2
    have b := (valid j jm).2.2
    rw [eq] at a
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  intro key
  unfold w Slot
  rw [key.1,key.2]

theorem updateAll (s : Input h m n v) (p : Ranks h m r)
    (count : atReg ρ .labels m) (dig : atReg ρ .dig d) (inside : d<n)
    (readBank : atReg ρ .blk 20) (rankBank : atReg ρ .seen 22) (markBank : atReg ρ .hit 23)
    {w : Nat→Nat} (bound : ∀i<m,w i<m) (slots : ∀i<m,Slot h v r d i=w i) :
    ∃ y,Exec h ρ (pass relabel) y (4+m*17) ∧ Input y m n v ∧ Ranks y m w ∧ Frame h y := by
  let I := fun k (u : Mem b)=> Input u m n v ∧
      (∀i<m,Slot u v r d i=w i) ∧
      (∀i<m,get u .gram 22 i 0 = if i<k then (w i:Int) else (r i:Int)) ∧ Frame h u
  have base : I 0 h := ⟨s,slots,fun i lt=>by rw [ite_eq_right (Nat.not_lt_zero i),p.read _ lt],Frame.refl h⟩
  have step (i : Nat) (lt : i<m) (u : Mem b) (a : I i u) :
      ∃y,Exec u (bind ρ .outer i) relabel y 14 ∧ I (i+1) y := by
    have si := s.rows.down (Nat.le_of_lt lt)
    have sw := s.rows.down (Nat.le_of_lt (bound _ lt))
    have elem : atReg (bind ρ .outer i) .outer i := one_bound si
    have rnk : Eval u (bind ρ .outer i) rank (r i) 4 := by
      have e := a.2.2.1 _ lt
      rw [ite_eq_right (Nat.lt_irrefl _)] at e
      rw [←e];exact .load (var_read (one_saved rankBank (by decide))) (var_read elem) zero_read
    have ltr : Eval u (bind ρ .outer i) letter (v i d) 4 := by
      rw [←a.1.read i lt d inside]
      exact .load (var_read (one_saved readBank (by decide))) (var_read elem) (var_read (one_saved dig (by decide)))
    have read : Eval u (bind ρ .outer i) (.load .gram (.reg .hit) rank letter) (w i) 10 := by
      rw [←a.2.1 _ lt];exact .load (var_read (one_saved markBank (by decide))) rnk ltr
    refine ⟨_,.store (var_read (one_saved rankBank (by decide))) (var_read elem) zero_read read,a.1.keep readBank.small sw (by decide),?_,?_,a.2.2.2.trans (Frame.put _ (.inl rfl))⟩
    · intro j le
      unfold Slot
      rw [read_put _ _ _ markBank.small (p.small _ le) (s.symbols _ le _ inside) 22 i 0
        (nat_fits sw)]
      rw [ite_eq_right (fun e=>(by decide : 23≠22) e.2.1)]
      exact a.2.1 j le
    intro j le
    rw [read_put _ _ _ rankBank.small (s.rows.down (Nat.le_of_lt le)) small_zero _ _ _
      (nat_fits sw),a.2.2.1 j le]
    split <;> grind
  obtain ⟨y,e,t⟩ := loop (i:=.outer) (body:=relabel) (c:=14) count I base step
  refine ⟨y,e,t.1,⟨fun i lt=>s.rows.down (Nat.le_of_lt (bound _ lt)),?_⟩,t.2.2.2⟩
  intro i lt
  rw [t.2.2.1 _ lt,ite_eq_left lt]

def Classes (v : Nat→Nat→Nat) (r : Nat→Nat) (m n : Nat) :=
  ∀i<m,∀j<m,r i=r j ↔ ∀d<n,v i d=v j d

theorem classify (s : Input h m n v)
    (count : atReg ρ .labels m) (width : atReg ρ .width n)
    (readBank : atReg ρ .blk 20) (rankBank : atReg ρ .seen 22) (markBank : atReg ρ .hit 23) :
    ∃ y,Exec h ρ build y (cost m n) ∧ Input y m n v ∧ Frame h y ∧
      ∃ r,Ranks y m r ∧ Classes v r m n ∧ ∀ i<m,r i≤m := by
  let I := fun k (u : Mem b)=>Input u m n v ∧ Frame h u ∧ ∃ r,Ranks u m r ∧ Classes v r m k ∧ ∀ i<m,r i≤m
  obtain ⟨h₀,init,s₀,p,frame⟩ := initRanks s count rankBank
  have base : I 0 h₀  := ⟨s₀,frame,_,p,by intro i im j jm;simp,fun _ _=>Nat.zero_le _⟩
  have step (d : Nat) (lt : d<n) (u : Mem b) (a : I d u) :
      ∃ y,Exec u (bind ρ .dig d) refineOnce y ((4+m*14)+(4+m*17)) ∧ I (d+1) y := by
    obtain ⟨s,frame,r,p,c,_⟩ := a
    have dig : atReg (bind ρ .dig d) .dig d := one_bound (s.cols.down (Nat.le_of_lt lt))
    have lbl : atReg (bind ρ .dig d) .labels m := one_saved count (by decide)
    obtain ⟨_,e,t,y,g,frameM⟩ := markAll s p lbl dig lt (one_saved readBank (by decide)) (one_saved rankBank (by decide)) (one_saved markBank (by decide))
    obtain ⟨w,bound,slots,ok⟩ := g.winner
    obtain ⟨_,e',t',y',frameR⟩ := updateAll t y lbl dig lt (one_saved readBank (by decide)) (one_saved rankBank (by decide)) (one_saved markBank (by decide)) bound slots
    refine ⟨_,.both e e',t',(frame.trans frameM).trans frameR,w,y',?_,fun _ il=>Nat.le_of_lt (bound _ il)⟩
    intro i im j jm
    rw [ok i im j jm,KeyEq,c i im j jm]
    constructor
    · rintro ⟨old,new⟩ k l
      by_cases h : k=d
      · exact h ▸ new
      exact old k (by omega)
    intro all
    exact ⟨fun k l=>all k (by omega),all d (by omega)⟩
  obtain ⟨_,e,a⟩ := loop (i:=.dig) (body:=refineOnce) (c:=(4+m*14)+(4+m*17)) width I base step
  exact ⟨_,.both init e,a⟩
#print axioms classify
end WordRAM.GaugeRelocated
