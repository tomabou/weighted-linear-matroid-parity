import WordRAMScan

namespace WordRAM
open WordGram

def target (V : Store) (w : Nat) : Bank → Nat → Nat → Nat → Int
  | .digit,t,i,d => V i (t,d)
  | .gram,t,i,j => gram V (cells w t) i j
  | _,_,_,_ => 0

variable {b k m r w a u t : Nat} {h h' h'' : Mem b} {ρ : Env b}
  {xs : Terms Nat} {V : Store}

/-- Locations are monotone *relative to a desired table*, not ordered by
their numerical contents. This avoids assumptions on uninitialized cells. -/
structure Better (V : Store) (w : Nat) (h h' : Mem b) : Prop where
  terms : ∀ bank, bank = .label ∨ bank = .coeff → ∀ t,
    get h' bank t 0 0 = get h bank t 0 0
  done : ∀ bank t i j, Small b t → Small b i → Small b j →
    get h bank t i j = target V w bank t i j → get h' bank t i j = target V w bank t i j

theorem Better.refl : Better V w h h := ⟨fun _ _ _ => rfl,fun _ _ _ _ _ _ _ e => e⟩

theorem Better.trans (l : Better V w h h') (r : Better V w h' h'') :
    Better V w h h'' :=
  ⟨fun a ha t => (r.terms a ha t).trans (l.terms a ha t),
    fun a t i j ht hi hj eq => r.done a t i j ht hi hj (l.done a t i j ht hi hj eq)⟩

theorem Better.pack (e : Better V w h h') (p : Packed h m a xs) : Packed h' m a xs := by
  induction p with
  | nil => exact .nil
  | cons _ hl hz lab coeff ih =>
    exact .cons ih hl hz ((e.terms _ (.inl rfl) _).trans lab) ((e.terms _ (.inr rfl) _).trans coeff)

theorem Better.table (e : Better V w h h') (tab : Table h V m r w)
    (sm : Small b m) (sr : Small b r) (sw : Small b w) : Table h' V m r w := by
  exact ⟨fun t lt i li d ld => e.done .digit t i d (sr.down (Nat.le_of_lt lt))
    (sm.down (Nat.le_of_lt li)) (sw.down (Nat.le_of_lt ld)) (tab.digits t lt i li d ld),
    fun t lt i li j lj => e.done .gram t i j (sr.down (Nat.le_of_lt lt))
    (sm.down (Nat.le_of_lt li)) (sm.down (Nat.le_of_lt lj)) (tab.matrix t lt i li j lj)⟩

theorem Better.write {bank : Bank} (data : bank = .digit ∨ bank = .gram)
    {i j : Nat} {z : Int} (hz : Fits b z) (eq : z = target V w bank t i j) :
    Better V w h (put h bank t i j z) := by
  constructor
  · intro x hx k
    have ne : x ≠ bank := by grind
    simp [get,put,ne]
  · intro x s l d hs hl hd ok
    rw [read_put _ _ _ hs hl hd _ _ _ hz]
    split
    · next e => rcases e with ⟨rfl,rfl,rfl,rfl⟩; exact eq
    exact ok

theorem written {bank : Bank} {i j : Nat} {z : Int}
    (st : Small b t) (si : Small b i) (sj : Small b j) (hz : Fits b z) :
    get (put h bank t i j z) bank t i j = z := by
  rw [read_put _ _ _ st si sj _ _ _ hz]
  simp

theorem one_bound {i : Reg} {k : Nat} (ok : Small b k) :
    atReg (bind ρ i k) i k := by simp [atReg,bind,decode (nat_fits ok)]

theorem one_saved {i j : Reg} {k : Nat} {v : Int}
    (h : atReg ρ i v) (ne : i ≠ j) : atReg (bind ρ j k) i v := by
  simpa only [atReg,bind,ite_eq_right ne] using h

theorem expand {n i : Reg} {body : Cmd} {fee : Nat}
    (len : atReg ρ n k) (post : Nat → Mem b → Prop)
    (stable : ∀ t < k, ∀ x y, Better V w x y → post t x → post t y)
    (step : ∀ t < k, ∀ x, Better V w h x → ∃ y,
      Exec x (bind ρ i t) body y fee ∧ Better V w x y ∧ post t y) :
    ∃ y, Exec h ρ (.loop i (.reg n) body) y (4+k*(fee+3)) ∧
      Better V w h y ∧ ∀ t < k, post t y := by
  have aux (j : Nat) (le : j ≤ k) : ∃ y, Steps h ρ i body j y (1+j*(fee+3)) ∧
      Better V w h y ∧ ∀ t < j, post t y := by
    induction j with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact ⟨h,.start,.refl,by omega⟩
    | succ j ih =>
      obtain ⟨x,prev,hx,old⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨y,run,hy,out⟩ := step j le x hx
      rw [Nat.succ_mul,show 1+(j*(fee+3)+(fee+3))=1+j*(fee+3)+fee+3 by omega]
      refine ⟨y,.step prev (len.small.down (Nat.le_of_succ_le le)) run,hx.trans hy,?_⟩
      intro t lt
      by_cases eq : t = j
      · exact eq ▸ out
      exact stable t (by omega) x y hy (old t (by omega))
  obtain ⟨y,run,good,done⟩ := aux k (Nat.le_refl _)
  rw [show 4+k*(fee+3) = 1+(1+k*(fee+3))+2 by omega]
  exact ⟨y,.loop (var_read len) run,good,done⟩

#print axioms expand
end WordRAM
