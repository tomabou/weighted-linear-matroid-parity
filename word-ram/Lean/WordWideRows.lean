import WordWideScan
namespace WordWide
open WordRAM
set_option maxHeartbeats 2000000

variable {b n m i j k l t : Nat} {h : Mem b} {ρ : Env b}
    {a c d e : Nat→Int} {x y z w : Int}

theorem gap_eq (a c d e : Nat→Int) (n : Nat) :
    low (delta a c d e) n=low a n+low c n-(low d n+low e n) := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    simp only [low,ih,delta,Int.sub_mul,Int.add_mul]
    omega

theorem Batch.exact (p : Batch h ρ (n+1) a c d e) (a₀ : File n x a) (c₀ : File n y c)
    (d₀ : File n z d) (e₀ : File n w e) :
    ∃ v t, Eval h ρ scan v t ∧ (v≤0 ↔ x+y≤z+w) ∧ (v=0 ↔ x+y=z+w) ∧
      -3≤v ∧ v≤3 ∧ t≤4+940*(n+1) := by
  obtain ⟨v,t,run,r,bound⟩ := p.run _ (Nat.le_refl _)
  have sp := r.sign (Int.pow_pos (by decide))
  rw [gap_eq,a₀.2,c₀.2,d₀.2,e₀.2] at sp
  exact ⟨_,_,.fold (var_read p.count) run,by omega,by omega,r.small.1,r.small.2,by omega⟩

theorem Batch.decide (p : Batch h ρ (n+1) a c d e) (a₀ : File n x a) (c₀ : File n y c)
    (d₀ : File n z d) (e₀ : File n w e) :
    ∃ t, Eval h ρ compare (if x+y≤z+w then 1 else 0) t ∧ t≤154+6580*(n+1) := by
  obtain ⟨v,t,scan,le,_,up,lo,cost⟩ := p.exact a₀ c₀ d₀ e₀
  obtain ⟨j,res,fee⟩ := p.toConstants.lookup scan (fun z => if z≤0 then 1 else 0)
    (fun z => by split <;> decide) (-3) (n:=7) (by omega)
  simp only [le] at res
  exact ⟨j,res,by omega⟩

/-- A row starts at (digit,i,0,0). Counter and both dynamic address fields
are bounded. All comparisons in the same table share a single width. -/
def Rows (h : Mem b) (n m : Nat) (u : Nat→Int) :=
  ∀ i<m, ∃ f,Column h (n+1) i f ∧ File n (u i) f

structure Query (ρ : Env b) (n i j k l : Nat) : Prop extends Constants ρ where
  count : atReg ρ .width (n+1)
  first : atReg ρ .ti i
  second : atReg ρ .tj j
  third : atReg ρ .outer k
  fourth : atReg ρ .inner l

theorem indexed {u : Nat→Int} (p : Rows h n m u) (q : Query ρ n i j k l)
    (a : i<m) (c : j<m) (d : k<m) (e : l<m) :
    ∃ t, Eval h ρ compare (if u i+u j≤u k+u l then 1 else 0) t ∧ t≤154+6580*(n+1) := by
  obtain ⟨a',fa,xa⟩ := p i a
  obtain ⟨c',fc,xc⟩ := p j c
  obtain ⟨d',fd,xd⟩ := p k d
  obtain ⟨e',fe,xe⟩ := p l e
  exact Batch.decide ⟨q.toConstants,q.count,⟨_,q.first,fa⟩,⟨_,q.second,fc⟩,
    ⟨_,q.third,fd⟩,⟨_,q.fourth,fe⟩⟩ xa xc xd xe

theorem available {u : Nat→Int} (size : Small b m) (width : Small b (n+1))
    (room : Small b 16) (bound : ∀ i<m, Fits n (u i)) :
    ∃ h : Mem b, Rows h n m u := by
  classical
  let f (i : Nat) (lt : i<m) := Classical.choose (fileExists (bound i lt))
  have yes (i : Nat) (lt : i<m) : File n (u i) (f i lt) :=
    Classical.choose_spec (fileExists (bound i lt))
  let h : Mem b := fun _ i k _ => if e : i.val<m then word b (f i.val e k.val) else word b 0
  refine ⟨h,?_⟩
  intro i lt
  have lim := size.down (Nat.le_of_lt lt)
  refine ⟨f i lt,⟨lim,?_,(yes i lt).1⟩,yes i lt⟩
  intro k hk
  have good : Fits b (f i lt k) := by
    apply room.down
    rcases (yes i lt).1 k hk with r|r <;> rw [r] <;> decide
  simp only [WordRAM.get,h,idx_eq lim,idx_eq (width.down (Nat.le_of_lt hk)),dite_eq_left lt,decode good]

#print axioms indexed
#print axioms available
end WordWide

