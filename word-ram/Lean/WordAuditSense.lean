import WordAuditCycle
namespace WordAudit.Sensor
open WordRAM
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {b e t g n d i j k p v : Nat} {ρ:Env b} {h a y:Mem b}

def front : Expr := .load .digit (.reg .outer) (.reg .ti) .zero
def back : Expr := .load .digit (.reg .tj) (.reg .ti) .zero
def activity : Expr := .test (.add front (.mul (.reg .old) back)) .zero (.reg .scale)
def even : Expr := .add (.reg .ti) (.reg .ti)
def odd : Expr := .add even (.reg .scale)
def deposit (x z:Expr) := Cmd.store .coeff x z (.reg .inner) activity
def body := Cmd.both (deposit (.reg .ti) (.reg .blocks))
  (.both (deposit even (.reg .blk)) (deposit odd (.reg .blk)))
def paint := Cmd.loop .ti (.reg .labels) body

structure Control (ρ:Env b) (e t g n:Nat) : Prop where
  lhs:atReg ρ .outer e
  rhs:atReg ρ .tj t
  gate:atReg ρ .inner g
  span:atReg ρ .labels n
  one:atReg ρ .scale (1:Nat)
  neg:atReg ρ .old (-1)
  three:atReg ρ .blocks (3:Nat)
  four:atReg ρ .blk (4:Nat)
  cap:Small b (2*n)

theorem Control.step (c:Control ρ e t g n) (d:Nat) :
    Control (WordRAM.bind ρ .ti d) e t g n :=
  ⟨c.lhs,c.rhs,c.gate,c.span,c.one,c.neg,c.three,c.four,c.cap⟩

def value (h:Mem b) (e t d:Nat) : Int :=
  if get h .digit e d 0=get h .digit t d 0 then 0 else 1

theorem fits (c:Control ρ e t g n) : Fits b (value h e t d):=by
  unfold value
  split
  · exact nat_fits small_zero
  exact nat_fits c.one.small

theorem observe (c:Control ρ e t g n) (atD:atReg ρ .ti d)
    (l:(get h .digit e d 0-get h .digit t d 0).natAbs≤2) :
    Eval h ρ activity (value h e t d) 13 := by
  have bound:Small b 4:=c.four.small
  unfold Small at bound
  have ex:Eval h ρ front (get h .digit e d 0) 4:=.load (var_read c.lhs) (var_read atD) zero_read
  have ey:Eval h ρ back (get h .digit t d 0) 4:=.load (var_read c.rhs) (var_read atD) zero_read
  have r:Fits b (get h .digit t d 0):=(h .digit (idx b t) (idx b d) (idx b 0)).property
  unfold Fits at r
  have diff:=Eval.add ex (Eval.mul (var_read c.neg) ey (by unfold Fits;omega)) (by unfold Fits;omega)
  unfold value
  split
  next eq =>
    rw [show get h .digit e d 0+ -1*get h .digit t d 0=0 by omega] at diff
    exact .yes diff zero_read
  next ne => exact .no diff (by omega) (var_read c.one)

def write (h:Mem b) (e t g d:Nat) :=
  let v:=value h e t d
  put (put (put h .coeff d 3 g v) .coeff (2*d) 4 g v) .coeff (2*d+1) 4 g v

theorem emit (c:Control ρ e t g n) (atD:atReg ρ .ti d) (lt:d<n)
    (l:(get h .digit e d 0-get h .digit t d 0).natAbs≤2) :
    Exec h ρ body (write h e t g d) 57 := by
  have hi:=c.cap.down (show 2*d+1≤2*n by omega)
  let h₁:=put h .coeff d 3 g (value h e t d)
  let h₂:=put h₁ .coeff (2*d) 4 g (value h e t d)
  have ee:Eval h₁ ρ even (2*d:Nat) 3:=by
    rw [show 2*d=d+d by omega,Int.natCast_add]
    exact .add (var_read atD) (var_read atD) (by rw [←Int.natCast_add];exact nat_fits (c.cap.down (by omega)))
  have eo:Eval h₂ ρ odd (2*d+1:Nat) 5:=by
    have ee':Eval h₂ ρ even (2*d:Nat) 3:=by
      rw [show 2*d=d+d by omega,Int.natCast_add]
      exact .add (var_read atD) (var_read atD) (by rw [←Int.natCast_add];exact nat_fits (c.cap.down (by omega)))
    rw [Int.natCast_add]
    exact .add ee' (var_read c.one) (nat_fits hi)
  have a:Exec h ρ (deposit (.reg .ti) (.reg .blocks)) h₁ 17:=
    .store (var_read atD) (var_read c.three) (var_read c.gate) (observe c atD l)
  have b₀:Exec h₁ ρ (deposit even (.reg .blk)) h₂ 19:=
    .store ee (var_read c.four) (var_read c.gate) (observe (h:=h₁) c atD l)
  have d₀:Exec h₂ ρ (deposit odd (.reg .blk)) (write h e t g d) 21:=
    .store eo (var_read c.four) (var_read c.gate) (observe (h:=h₂) c atD l)
  exact .both a (.both b₀ d₀)

def Change (h y:Mem b) (g:Nat) : Prop :=
  ∀a i j k,y a i j k≠h a i j k→a=.coeff ∧ (j.val=3 ∨ j.val=4) ∧ k.val=g

theorem Change.refl (h:Mem b) : Change h h g := fun _ _ _ _ bad=>False.elim (bad rfl)

theorem Change.more {v:Int} (first:Change a h g) (t:j=3 ∨ j=4) :
    Change a (put h .coeff i j g v) g:=by
  intro q x r z ne
  by_cases on:q=.coeff ∧ x.val=i ∧ r.val=j ∧ z.val=g
  · exact ⟨on.1,by rw [on.2.2.1];exact t,on.2.2.2⟩
  exact first q x r z (fun e=>ne ((ite_eq_right on).trans e))

theorem Change.digit (p:Change a y g) : y .digit=a .digit:=by
  funext x j k
  by_cases e:y .digit x j k=a .digit x j k
  · exact e
  exact False.elim (by have:Bank.digit=.coeff:=(p _ _ _ _ e).1;contradiction)

theorem Change.keep (p:Change a y g) {l:Bank}
    (test:l≠.coeff ∨ Small b j ∧ j≠3 ∧ j≠4 ∨ Small b k ∧ k≠g) :
    get y l i j k=get a l i j k := by
  unfold WordRAM.get
  by_cases eq:y l (idx b i) (idx b j) (idx b k)=a l (idx b i) (idx b j) (idx b k)
  · rw [eq]
  obtain ⟨rfl,h,z⟩:=p _ _ _ _ eq
  rcases test with no|⟨sj,n3,n4⟩|⟨sk,nk⟩
  · contradiction
  · rw [idx_eq sj] at h;omega
  rw [idx_eq sk] at z;contradiction

structure Progress (a y:Mem b) (e t g n:Nat) : Prop where
  change:Change a y g
  digits:∀d<n,get y .coeff d 3 g=value a e t d
  pairs:∀d<n,∀i,i=2*d ∨ i=2*d+1→get y .coeff i 4 g=value a e t d

theorem step (c:Control ρ e t g n) (z:Progress a h e t g d) (lt:d<n) :
    Progress a (write h e t g d) e t g (d+1) := by
  have valid:Small b (2*n):=c.cap
  have fr:Small b 3:=c.three.small
  have ff:Small b 4:=c.four.small
  have gi:Small b g:=c.gate.small
  have eq:value h e t d=value a e t d:=by unfold value WordRAM.get;rw [z.change.digit]
  have fit:Fits b (value h e t d):=fits c
  refine ⟨((z.change.more (.inl rfl)).more (.inr rfl)).more (.inr rfl),?_,?_⟩
  · intro l hl
    have sl:Small b l:=valid.down (by omega)
    unfold write
    simp only [read_put _ _ _ sl fr gi _ _ _ fit]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with low|same
    · simpa [show l≠d by omega] using z.digits _ low
    rw [same];simp [eq]
  intro l hl x pos
  have sx:Small b x:=valid.down (by omega)
  unfold write
  simp only [read_put _ _ _ sx ff gi _ _ _ fit]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with low|same
  · simpa [show x≠2*d+1 by omega,show x≠2*d by omega] using z.pairs _ low x pos
  subst l
  rcases pos with rfl|rfl <;> simp [eq]

theorem loop (c:Control ρ e t g n) 
    (range:∀d<n,(get a .digit e d 0-get a .digit t d 0).natAbs≤2) :
    ∃y,Exec a ρ paint y (4+n*(57+3)) ∧ Progress a y e t g n := by
  apply GaugeClass.loop c.span (fun d h=>Progress a h e t g d)
    ⟨Change.refl a,fun _ h=>by omega,fun _ h=>by omega⟩
  intro d lt h init
  have z:(get h .digit e d 0-get h .digit t d 0).natAbs≤2:=by
    unfold WordRAM.get;rw [init.change.digit];exact range d lt
  exact ⟨_,emit (c.step d) (one_bound (c.span.small.down (Nat.le_of_lt lt))) lt z,step c init lt⟩

#print axioms loop
end WordAudit.Sensor
