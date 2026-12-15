import WordGaugeNorm
/-! Fourfold signed input, twofold bounded labels. An exact fixed
two-letter normalization loop, with a *constant-size* truth table.
The caller supplies raw signed coefficients encoded on plane 1.
Plane 0 is the in-place classifier's input. -/
namespace WordRAM.GaugeNormalize
open PortChart.Exit.Reopen.Gauge.Word (base advanceDigit Run pack)
open WordRAM.GaugeClass (loop)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {b m n i j d : Nat} {h h' : Mem b} {ρ : Env b}
  {v f c : Nat→Nat→Int}

def raw (x : Int) := (x+128).toNat
def bias (x : Int) := (x+8).toNat

/-- The entries used by successful calls are bounded; arbitrary cells
not used by a run can be set to zero. -/
structure ROM (h : Mem b) : Prop where
  room : Small b 255
  digit : ∀ x y z:Int,x.natAbs≤127→y.natAbs≤127→z.natAbs≤5→
    get h .coeff (raw x) (raw y) (bias z) = pack (base x y z)
  carry : ∀ x y z:Int,x.natAbs≤127→y.natAbs≤127→z.natAbs≤5→
    get h .label (raw x) (raw y) (bias z) = bias (advanceDigit x y z)

structure In (h : Mem b) (m n : Nat) (v : Nat→Nat→Int) : Prop where
  table : ROM h
  rows : Small b m
  cols : Small b n
  data : ∀i<m,∀d≤n,get h .digit i d 1=raw (v i d)

theorem raw_fit (r : Small b 255) {z : Int} (p : z.natAbs≤127) : Small b (raw z) :=
  r.down (by unfold raw;omega)

theorem bias_fit (r : Small b 255) {z : Int} (p : z.natAbs≤5) : Small b (bias z) :=
  r.down (by unfold bias;omega)

theorem pack_fit (r : Small b 255) (x : Int) : Small b (pack x) :=
  r.down (Nat.le_trans (Nat.min_le_left _ _) (by decide))

theorem In.keep (s : In h m n v) {a : Bank} {x y t : Nat}
    (ok : a=.digit ∨ a=.gram) (e : Small b t) :
    In (put h a x y 0 t) m n v := by
  have room := s.table.room
  refine ⟨⟨room,?_,?_⟩,s.rows,s.cols,?_⟩
  · intro i j z l p q
    rw [read_put _ _ _ (raw_fit room l) (raw_fit room p) (bias_fit room q) _ _ _
      (nat_fits e),ite_eq_right (by grind),s.table.digit _ _ _ l p q]
  · intro i j z l p q
    rw [read_put _ _ _ (raw_fit room l) (raw_fit room p) (bias_fit room q) _ _ _
      (nat_fits e),ite_eq_right (by grind),s.table.carry _ _ _ l p q]
  intro i lt d le
  rw [read_put _ _ _ (s.rows.down (Nat.le_of_lt lt)) (s.cols.down le) (room.down
    (by decide : 1≤255)) _ _ _ (nat_fits e),ite_eq_right (by grind),s.data _ lt _ le]

def cell (idx : Expr) : Expr := .load .digit (.reg .outer) idx (.reg .scale)
def next : Expr := .add (.reg .dig) (.reg .scale)
def incoming : Expr := .load .gram .zero .zero .zero
def lookup (a : Bank) : Expr := .load a (cell (.reg .dig)) (cell next) incoming
def tick : Cmd := .both (.store .digit (.reg .outer) (.reg .dig) .zero (lookup .coeff))
  (.store .gram .zero .zero .zero (lookup .label))
def reset : Cmd := .store .gram .zero .zero .zero (.reg .old)
def line : Cmd := .both reset (.loop .dig (.reg .width) tick)
def program : Cmd := .loop .outer (.reg .labels) line

structure Call (ρ : Env b) (m n : Nat) : Prop where
  count : atReg ρ .labels m
  width : atReg ρ .width n
  one : atReg ρ .scale 1
  eight : atReg ρ .old 8

theorem load (s : In h m n v) (row : atReg ρ .outer i) (col : atReg ρ .dig d)
    (one : atReg ρ .scale 1) (lt : i<m) (le : d<n)
    (a : Bank) {z : Int} (carry : get h .gram 0 0 0=bias z) :
    Eval h ρ (lookup a)
      (get h a (raw (v i d)) (raw (v i (d+1))) (bias z)) 15 := by
  have v₁ : Eval h ρ (cell (.reg .dig)) (raw (v i d)) 4 := by
    rw [←s.data _ lt _ (Nat.le_of_lt le)]
    exact .load (var_read row) (var_read col) (var_read one)
  have v₂ : Eval h ρ (cell next) (raw (v i (d+1))) 6 := by
    have nxt : Eval h ρ next ((d+1:Nat):Int) 3 :=
      .add (var_read col) (var_read one) (nat_fits (s.cols.down le))
    rw [←s.data _ lt _ le]
    exact .load (var_read row) nxt (var_read one)
  have c : Eval h ρ incoming (bias z) 4 := by
    rw [←carry];exact .load zero_read zero_read zero_read
  exact .load v₁ v₂ c

def Out (h : Mem b) (f : Nat→Nat→Int) (i d : Nat) :=
  get h .digit i d 0=pack (f i d)

def Holds (h : Mem b) (f : Nat→Nat→Int) (n i : Nat) :=
  ∀j<i,∀d<n,Out h f j d

theorem step (s : In h m n v) (row : atReg ρ .outer i) (col : atReg ρ .dig d)
    (one : atReg ρ .scale 1) (lt : i<m) (le : d<n)
    (a : Run n (v i) (f i) (c i))
    (carry : get h .gram 0 0 0=bias (c i d)) :
    ∃ y,Exec h ρ tick y 38 ∧ In y m n v ∧
      get y .gram 0 0 0=bias (c i (d+1)) ∧ Out y f i d ∧
      ∀j<m,∀e<n,j≠i ∨ e≠d → Out h f j e → Out y f j e := by
  have x := load s row col one lt le .coeff carry
  rw [s.table.digit _ _ _ (a.data _ (Nat.le_of_lt le)) (a.data _ le)
    (a.carry _ (Nat.le_of_lt le)),a.digit d le] at x
  have val := pack_fit s.table.room (f i d)
  have mid := s.keep (x:=i) (y:=d) (.inl rfl) val
  have same : get (put h .digit i d 0 (pack (f i d))) .gram 0 0 0=bias (c i d) := by
    rw [read_put _ _ _ small_zero small_zero small_zero _ _ _ (nat_fits val),
      ite_eq_right (by grind),carry]
  have z := load mid row col one lt le .label same
  rw [mid.table.carry _ _ _ (a.data _ (Nat.le_of_lt le)) (a.data _ le)
    (a.carry _ (Nat.le_of_lt le)),a.next d le] at z
  have top := bias_fit s.table.room (a.carry _ le)
  refine ⟨_,.both (.store (var_read row) (var_read col) zero_read x)
    (.store zero_read zero_read zero_read z),mid.keep (.inr rfl) top,?_,?_,?_⟩
  · rw [read_put _ _ _ small_zero small_zero small_zero _ _ _ (nat_fits top),
      ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  · unfold Out
    rw [read_put _ _ _ row.small col.small small_zero _ _ _ (nat_fits top),
      ite_eq_right (by grind),read_put _ _ _ row.small col.small small_zero _ _ _ (nat_fits val),
      ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  intro j jm e en ne prev
  have sj := s.rows.down (Nat.le_of_lt jm)
  have se := s.cols.down (Nat.le_of_lt en)
  unfold Out
  rw [read_put _ _ _ sj se small_zero _ _ _ (nat_fits top),
    ite_eq_right (by grind),read_put _ _ _ sj se small_zero _ _ _ (nat_fits val),
    ite_eq_right (by grind)]
  exact prev

theorem row_run (s : In h m n v) (row : atReg ρ .outer i) (call : Call ρ m n)
    (lt : i<m) (a : Run n (v i) (f i) (c i)) (past : Holds h f n i) :
    ∃ y,Exec h ρ line y (5+(4+n*41)) ∧ In y m n v ∧ Holds y f n (i+1) := by
  let I := fun d (u : Mem b)=>In u m n v ∧ Holds u f n i ∧
    (∀e<d,Out u f i e) ∧ get u .gram 0 0 0=bias (c i d)
  let first := put h .gram 0 0 0 8
  have eight := call.eight.fit
  have start : I 0 first := by
    refine ⟨s.keep (t:=8) (.inr rfl) eight,?_,by intro e le;omega,?_⟩
    · intro j ji e en
      unfold Out first
      rw [read_put _ _ _ (s.rows.down (by omega : j≤m)) (s.cols.down (Nat.le_of_lt en))
        small_zero _ _ _ eight,ite_eq_right (by grind)]
      exact past j ji e en
    unfold first
    rw [read_put _ _ _ small_zero small_zero small_zero _ _ _ eight,
      ite_eq_left ⟨rfl,rfl,rfl,rfl⟩,a.initial];rfl
  have next_step (d : Nat) (le : d<n) (u : Mem b) (pre : I d u) :
      ∃ y,Exec u (bind ρ .dig d) tick y 38 ∧ I (d+1) y := by
    have col : atReg (bind ρ .dig d) .dig d := one_bound (s.cols.down (Nat.le_of_lt le))
    obtain ⟨y,e,t,z,w,l⟩ := step pre.1 (one_saved row (by decide)) col
      (one_saved call.one (by decide)) lt le a pre.2.2.2
    refine ⟨y,e,t,?_,?_,z⟩
    · intro j ji d dn
      exact l j (by omega) d dn (.inl (by omega)) (pre.2.1 _ ji _ dn)
    intro q qd
    by_cases b : q=d
    · exact b ▸ w
    exact l i lt q (by omega) (.inr b) (pre.2.2.1 _ (by omega))
  obtain ⟨y,e,t,p,q,_⟩ := loop (i:=.dig) (body:=tick) (c:=38) call.width I start next_step
  refine ⟨y,.both (.store zero_read zero_read zero_read (var_read call.eight)) e,t,?_⟩
  intro j ji d dn
  by_cases b : j=i
  · exact b ▸ q d dn
  exact p j (by omega) d dn

theorem execute (s : In h m n v) (call : Call ρ m n)
    (a : ∀i<m,Run n (v i) (f i) (c i)) :
    ∃ y,Exec h ρ program y (4+m*(12+n*41)) ∧
      GaugeClass.Input y m n (fun i d=>pack (f i d)) := by
  let I := fun i (u : Mem b)=>In u m n v ∧ Holds u f n i
  have init : I 0 h := ⟨s,by intro j lt;omega⟩
  have aux (i : Nat) (lt : i<m) (u : Mem b) (pre : I i u) :
      ∃ y,Exec u (bind ρ .outer i) line y (5+(4+n*41)) ∧ I (i+1) y :=
    row_run pre.1 (one_bound (s.rows.down (Nat.le_of_lt lt)))
      ⟨one_saved call.count (by decide),one_saved call.width (by decide),
       one_saved call.one (by decide),one_saved call.eight (by decide)⟩ lt (a _ lt) pre.2
  obtain ⟨y,e,t,p⟩ := loop (i:=.outer) (body:=line) (c:=5+(4+n*41)) call.count I init aux
  rw [show 5+(4+n*41)+3=12+n*41 by omega] at e
  exact ⟨y,e,t.rows,t.cols,fun _ _ _ _=>pack_fit s.table.room _,p⟩
#print axioms execute
end WordRAM.GaugeNormalize
