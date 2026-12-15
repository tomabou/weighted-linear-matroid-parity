import WordGaugeClass

/-! Extend already classified auxiliary strings by one sparse,
polynomially bounded primary word. The marking table is never
initialized across its alphabet; only actually occurring keys are
written and subsequently read. -/
namespace WordRAM.GaugeClass
set_option maxHeartbeats 1000000
variable {b m n K : Nat} {h : Mem b} {ρ : Env b}
  {v : Nat→Nat→Nat} {r : Nat→Nat}

def primarySymbol (K : Nat) (p : Int) : Nat := ((K:Int)+p).toNat

theorem primary_symbol {l r : Int} (L : l.natAbs≤K) (R : r.natAbs≤K) :
    primarySymbol K l=primarySymbol K r ↔ l=r := by
  unfold primarySymbol
  omega

theorem primary_bound {p : Int} (L : p.natAbs≤K) :
    primarySymbol K p≤2*K := by unfold primarySymbol;omega

theorem refineLast (s : Input h m (n+1) v) (p : Ranks h m r)
    (classes : Classes v r m n) (count : atReg ρ .labels m) (dig : atReg ρ .dig n) :
    ∃ y r',Exec h ρ refineOnce y (8+31*m) ∧ Input y m (n+1) v ∧ Ranks y m r' ∧ Classes v r' m (n+1) := by
  have last : n<n+1 := Nat.lt_succ_self _
  obtain ⟨_,e,t,y,g⟩ := markAll s p count dig last
  obtain ⟨w,bound,slots,ok⟩ := g.winner
  obtain ⟨z,f,t',y'⟩ := updateAll t y count dig last bound slots
  have fee : (4+m*14)+(4+m*17)=8+31*m := by omega
  refine ⟨z,w,fee ▸ .both e f,t',y',?_⟩
  intro i im j jm
  rw [ok i im j jm,KeyEq,classes i im j jm]
  constructor
  · rintro ⟨earlier,last⟩ k lim
    by_cases eq:k=n
    · exact eq ▸ last
    exact earlier k (by omega)
  · intro l
    exact ⟨fun k lt=>l k (by omega),l n (by omega)⟩

def extend (v : Nat→Nat→Nat) (p : Nat→Int) (n K : Nat) : Nat→Nat→Nat :=
  fun i d=>if d=n then primarySymbol K (p i) else v i d

theorem combined {p : Nat→Int} (c : Classes (extend v p n K) r m (n+1))
    (bounded : ∀i<m,(p i).natAbs≤K) {i j : Nat} (hi : i<m) (hj : j<m) :
    r i=r j ↔ (∀d<n,v i d=v j d) ∧ p i=p j := by
  rw [c i hi j hj]
  constructor
  · intro a
    refine ⟨fun d hd=>by simpa only [extend,ite_eq_right (Nat.ne_of_lt hd)] using a d (by omega),?_⟩
    apply (primary_symbol (bounded i hi) (bounded j hj)).mp
    simpa only [extend,ite_true] using a n (by omega)
  · rintro ⟨a,h⟩ d hd
    by_cases e : d=n
    · subst d
      simp only [extend,ite_true,h]
    simpa only [extend,ite_eq_right e] using a d (by omega)

#print axioms refineLast
#print axioms combined
end WordRAM.GaugeClass
