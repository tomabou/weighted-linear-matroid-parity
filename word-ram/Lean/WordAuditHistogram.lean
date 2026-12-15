import WordAuditRankCore
import WordGaugeClass
namespace WordAudit.Radix
open WordRAM
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
variable {m n i j x y b d:Nat} {h u t:Mem b} {ρ:Env b}
  {R X:Nat→Nat} {A:Nat→Nat→Int}

variable {k : Nat}


def Hist (h:Mem b) (m:Nat) (X:Nat→Nat) (k:Nat) : Prop :=
  ∀ j<5*m,WordRAM.get h .gram j 0 0=total X k j

def Prefix (h:Mem b) (m:Nat) (X:Nat→Nat) (k:Nat) : Prop :=
  ∀ j≤k,WordRAM.get h .gram j 1 0=below X m j

theorem fresh (v:Config ρ m n) (s:Rows h m n A) :
    ∃ t,Exec h ρ init t (4+m*8) ∧ Ready t m n A 0 := by
  have aux : ∃ t,Exec h ρ init t (4+m*8) ∧ Rows t m n A ∧
      ∀ j<m,WordRAM.get t .label j 1 0=radix A m 0 j := by
    apply GaugeClass.loop (c:=5) v.rows
      (fun i t=>Rows t m n A ∧ ∀j<i,WordRAM.get t .label j 1 0=radix A m 0 j)
      ⟨s,by intro i hi;omega⟩
    intro i lt u r
    have top:Small b m:=v.rows.small
    have si:=top.down (Nat.le_of_lt lt)
    refine ⟨_,.store (var_read (one_bound si)) (var_read (config_i v i).unit) zero_read zero_read,
      r.1.keep (by decide),?_⟩
    intro j le
    have su:Small b 1:=v.unit.small
    rw [read_put _ _ _ (top.down (show j≤m by omega)) su small_zero _ _ _ (nat_fits small_zero)]
    split
    · rfl
    next no=>exact r.2 j (by grind)
  obtain ⟨t,e,f,g⟩:=aux
  exact ⟨t,e,f,g⟩

theorem cleared (v:Config ρ m n) (s:Ready h m n A d) (X:Nat→Nat) :
    ∃ t,Exec h ρ clear t (4+5*m*8) ∧ Ready t m n A d ∧ Hist t m X 0 := by
  apply GaugeClass.loop (c:=5) v.width
    (fun i t=>Ready t m n A d ∧ ∀j<i,WordRAM.get t .gram j 0 0=total X 0 j)
    ⟨s,by intro i hi;omega⟩
  intro i lt u r
  have top:Small b (5*m):=v.width.small
  change i<5*m at lt
  have si:=top.down (Nat.le_of_lt lt)
  refine ⟨_,.store (var_read (one_bound si)) zero_read zero_read zero_read,r.1.keep,?_⟩
  intro j le
  rw [read_put _ _ _ (top.down (show j≤5*m by omega)) small_zero small_zero _ _ _ (nat_fits small_zero)]
  split
  · rfl
  next no=>exact r.2 j (by grind)

theorem collected (v:Config ρ m n) (s:Ready h m n A d) (column:atReg ρ .dig d)
    (hd:d<n) (empty:Hist h m (bucket A (radix A m d) m d) 0) :
    ∃ t,Exec h ρ collect t (4+m*37) ∧ Ready t m n A d ∧ Hist t m (bucket A (radix A m d) m d) m := by
  let X:=bucket A (radix A m d) m d
  apply GaugeClass.loop (c:=34) v.rows
    (fun i t=>Ready t m n A d ∧ Hist t m X i) ⟨s,empty⟩
  intro i lt u r
  have top:Small b (5*m):=v.width.small
  have width:Small b m:=v.rows.small
  have si:=width.down (Nat.le_of_lt lt)
  have limit:X i<5*m:=in_range s.bound (fun _ hi=>narrow A d hi) d lt
  have addr:Eval u (WordRAM.bind ρ .outer i) address (X i) 13 :=
    getSlot (config_i v i) (one_bound si) (one_saved column (by decide)) lt hd
      (r.1.cell _ lt _ hd) (r.1.bound _ lt) (r.1.rank _ lt)
  have old:Eval u (WordRAM.bind ρ .outer i) (.load .gram address .zero .zero) (total X i (X i)) 16:=by
    rw [←r.2 _ limit];exact .load addr zero_read zero_read
  have qty:=(count X i (X i)).1
  have fit:=nat_fits (width.down (show total X i (X i)+1≤m by omega))
  have inc:Eval u (WordRAM.bind ρ .outer i) (.add (.load .gram address .zero .zero) (.reg .scale))
      (total X i (X i)+1:Nat) 18:=by
    rw [Int.natCast_add] at fit ⊢
    exact .add old (var_read (config_i v i).unit) fit
  refine ⟨_,.store addr zero_read zero_read inc,r.1.keep,?_⟩
  intro j le
  rw [read_put _ _ _ (top.down (Nat.le_of_lt le)) small_zero small_zero _ _ _ fit,total]
  by_cases eq:X i=j
  · subst j;simp
  simp [eq,Ne.symm eq,r.2 _ le]


theorem summed (v:Config ρ m n) (s:Ready h m n A d) (hist:Hist h m X m) :
    ∃ t,Exec h ρ (.both base (slots step)) t (5+(4+5*m*18)) ∧
      Ready t m n A d ∧ Hist t m X m ∧ Prefix t m X (5*m) := by
  have top:Small b (5*m):=v.width.small
  have unit:Small b 1:=v.unit.small
  let t:=put h .gram 0 1 0 (0:Nat)
  have baseRun:Exec h ρ base t 5:=.store zero_read (var_read v.unit) zero_read zero_read
  have hist0:Hist t m X m:=by
    intro j le
    unfold t
    rw [read_put _ _ _ (top.down (Nat.le_of_lt le)) small_zero small_zero _ _ _ (nat_fits small_zero)]
    simp [hist _ le]
  have p0:Prefix t m X 0:=by
    intro j le
    have eq:j=0:=by omega
    subst j
    unfold t
    rw [read_put _ _ _ small_zero unit small_zero _ _ _ (nat_fits small_zero)]
    simp [first]
  suffices ex:∃ w,Exec t ρ (slots step) w (4+5*m*18) ∧
      Ready w m n A d ∧ Hist w m X m ∧ Prefix w m X (5*m) by
    obtain ⟨w,e,f⟩:=ex
    exact ⟨w,.both baseRun e,f⟩
  apply GaugeClass.loop (c:=15) v.width
    (fun i w=>Ready w m n A d ∧ Hist w m X m ∧ Prefix w m X i) ⟨s.keep,hist0,p0⟩
  intro i lt u r
  change i<5*m at lt
  have si:=top.down (Nat.le_of_lt lt)
  have row:atReg (WordRAM.bind ρ .outer i) .outer i:=one_bound si
  have su:=(config_i v i).unit
  have snew:=nat_fits (top.down (show i+1≤5*m from lt))
  have addr:Eval u (WordRAM.bind ρ .outer i) (.add (.reg .outer) (.reg .scale)) (i+1:Nat) 3:=by
    rw [Int.natCast_add] at snew ⊢
    exact .add (var_read row) (var_read su) snew
  have prev:Eval u (WordRAM.bind ρ .outer i)
      (.load .gram (.reg .outer) (.reg .scale) .zero) (below X m i) 4:=by
    rw [←r.2.2 i (Nat.le_refl _)]
    exact .load (var_read row) (var_read su) zero_read
  have cur:Eval u (WordRAM.bind ρ .outer i)
      (.load .gram (.reg .outer) .zero .zero) (total X m i) 4:=by
    rw [←r.2.1 _ lt]
    exact .load (var_read row) zero_read zero_read
  have val:=nat_fits (v.rows.small.down (count X m (i+1)).2)
  have upd:Eval u (WordRAM.bind ρ .outer i)
      (.add (.load .gram (.reg .outer) (.reg .scale) .zero) (.load .gram (.reg .outer) .zero .zero))
      (below X m (i+1)) 9:=by
    rw [scan,Int.natCast_add] at val ⊢
    exact .add prev cur val
  refine ⟨_,.store addr (var_read su) zero_read upd,r.1.keep,?_,?_⟩
  · intro j le
    rw [read_put _ _ _ (top.down (Nat.le_of_lt le)) small_zero small_zero _ _ _ val]
    simp [r.2.1 _ le]
  intro j le
  rw [read_put _ _ _ (top.down (show j≤5*m by omega)) unit small_zero _ _ _ val]
  split
  next yes=>rw [yes.2.1]
  next no=>exact r.2.2 _ (by grind)


theorem assigned (v:Config ρ m n) (s:Ready h m n A d) (column:atReg ρ .dig d)
    (hd:d<n) (pref:Prefix h m (bucket A (radix A m d) m d) (5*m)) :
    ∃ t,Exec h ρ (rowLoop finish) t (4+m*23) ∧ Ready t m n A (d+1) := by
  let X:=bucket A (radix A m d) m d
  let I:=fun (i:Nat) (u:Mem b)=>Rows u m n A ∧ Prefix u m X (5*m) ∧
    ∀j<m,WordRAM.get u .label j 1 0=radix A m (if j<i then d+1 else d) j
  have initial:I 0 h:=by
    refine ⟨s.toRows,pref,?_⟩
    intro j le
    simpa using s.rank _ le
  suffices ex:∃ t,Exec h ρ (rowLoop finish) t (4+m*23) ∧ I m t by
    obtain ⟨t,e,q,_,final⟩:=ex
    exact ⟨t,e,q,fun j le=>by simpa [le] using final _ le⟩
  apply GaugeClass.loop (c:=20) v.rows I initial
  intro i lt u r
  have top:Small b (5*m):=v.width.small
  have width:Small b m:=v.rows.small
  have si:=width.down (Nat.le_of_lt lt)
  have limit:X i<5*m:=in_range s.bound (fun _ hi=>narrow A d hi) d lt
  have addr:Eval u (WordRAM.bind ρ .outer i) address (X i) 13 :=
    getSlot (config_i v i) (one_bound si) (one_saved column (by decide)) lt hd
      (r.1.cell _ lt _ hd) (r.1.bound _ lt) (by simpa using r.2.2 i lt)
  have su:=(config_i v i).unit
  have digit:Eval u (WordRAM.bind ρ .outer i) (.load .gram address (.reg .scale) .zero)
      (radix A m (d+1) i) 16:=by
    change Eval _ _ _ (below X m (X i)) _
    rw [←r.2.1 _ (Nat.le_of_lt limit)]
    exact .load addr (var_read su) zero_read
  have fit:=nat_fits (width.down (Nat.le_of_lt (narrow A (d+1) lt)))
  have unit:Small b 1:=v.unit.small
  refine ⟨_,.store (var_read (one_bound si)) (var_read su) zero_read digit,
    r.1.keep (by decide),?_,?_⟩
  · intro j le
    rw [read_put _ _ _ (top.down le) unit small_zero _ _ _ fit]
    simp [r.2.1 _ le]
  intro j le
  rw [read_put _ _ _ (width.down (Nat.le_of_lt le)) unit small_zero _ _ _ fit]
  split
  next yes=>rw [yes.2.1,ite_eq_left (by omega)]
  next no=>
    have ne:j≠i:=fun eq=>no ⟨rfl,eq,rfl,rfl⟩
    rw [r.2.2 _ le,show (if j<i+1 then d+1 else d)=(if j<i then d+1 else d) by split <;> split <;> omega]

def passFee (m:Nat) := 4+5*m*8+(4+m*37+(5+(4+5*m*18)+(4+m*23)))
def fee (m n:Nat) := 4+m*8+(4+n*(passFee m+3))

theorem passed (v:Config ρ m n) (s:Ready h m n A d) (column:atReg ρ .dig d)
    (hd:d<n) : ∃ t,Exec h ρ pass t (passFee m) ∧ Ready t m n A (d+1) := by
  obtain ⟨t,e,t1,t2⟩:=cleared v s (bucket A (radix A m d) m d)
  obtain ⟨u,f,u1,u2⟩:=collected v t1 column hd t2
  obtain ⟨w,g,w1,_,w2⟩:=summed v u1 u2
  obtain ⟨y,p,q⟩:=assigned v w1 column hd w2
  unfold passFee
  generalize 5+(4+5*m*18)=c at g ⊢
  cases g with
  | both g1 g2=>rw [Nat.add_assoc _ _ (4+m*23)];exact ⟨y,.both e (.both f (.both g1 (.both g2 p))),q⟩

theorem materialize (v:Config ρ m n) (s:Rows h m n A) :
    ∃ t,Exec h ρ build t (fee m n) ∧ Ready t m n A n := by
  obtain ⟨t,e,t1⟩:=fresh v s
  have whole:∃ y,Exec t ρ (.loop .dig (.reg .blocks) pass) y (4+n*(passFee m+3)) ∧
      Ready y m n A n := by
    apply GaugeClass.loop (c:=passFee m) v.height (fun d u=>Ready u m n A d) t1
    intro i lt u r
    exact passed (config_d v i) r (one_bound (v.height.small.down (Nat.le_of_lt lt))) lt
  obtain ⟨y,f,s'⟩:=whole
  exact ⟨y,.both e f,s'⟩

#print axioms materialize
#print axioms summed
#print axioms collected
end WordAudit.Radix
