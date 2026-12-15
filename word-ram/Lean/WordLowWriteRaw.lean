import WordLowSeed
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Write
variable {L : Nat} {xs : Nat→Nat→Int} {e : Expr}

structure Stable (old h : Mem b) : Prop where
  plane : ∀ p, Small b p → p≠0 → ∀ i k,get h .gram p i k=get old .gram p i k
  main : h .digit=old .digit

theorem Stable.refl : Stable old old := ⟨fun _ _ _ _ _=>rfl,rfl⟩

theorem Stable.store (p : Stable old h) (i k : Nat) (v : Int) :
    Stable old (put h .gram 0 i k v) := by
  constructor
  · intro z sz ne j l
    rw [←p.plane _ sz ne]
    simp [get,put,idx_eq sz,ne]
  · rw [←p.main];funext a c d;simp [put]

structure Header (ρ : Env b) (n m : Nat) : Prop extends Const ρ where
  count : atReg ρ .ti (m+1)
  width : atReg ρ .inner (n+1)

structure Exact (e : Expr) (old : Mem b) (n m : Nat) (xs : Nat→Nat→Int) (L : Nat) : Prop where
  value : ∀ {h : Mem b} {ρ : Env b} {i k : Nat},Stable old h → Const ρ →
    atReg ρ .old i → atReg ρ .dig k → i≤m → k≤n →
    ∃ q, Eval h ρ e (xs i k) q ∧ q≤L
  size : ∀ i≤m, Within (n+1) (xs i) 16

def cell (e : Expr) : Cmd := .store .gram .zero (.reg .old) (.reg .dig) e
def fill (e : Expr) : Cmd := .loop .dig (.reg .inner) (cell e)
def draw (e : Expr) : Cmd := .loop .old (.reg .ti) (fill e)

structure Wrote (old h : Mem b) (n i k : Nat) (xs : Nat→Nat→Int) : Prop extends Stable old h where
  past : ∀ j<i, ∀ l<n+1, get h .gram 0 j l=xs j l
  cur : ∀ l<k, get h .gram 0 i l=xs i l

theorem Wrote.step (p : Wrote old h n i k xs) (a : Header ρ n m) (d : Exact e old n m xs L)
    (si : i≤m) (sk : k≤n) :
    ∃ h' q, Exec h (bind (bind ρ .old i) .dig k) (cell e) h' q ∧
      Wrote old h' n i (k+1) xs ∧ q≤L+4 := by
  have vi := a.count.small.down (show i≤m+1 by omega)
  have vk := a.width.small.down (show k≤n+1 by omega)
  let ρ' := bind (bind ρ .old i) .dig k
  have ai : atReg ρ' .old i := one_saved (one_bound vi) (by decide)
  have ak : atReg ρ' .dig k := one_bound vk
  have c : Const ρ' := ⟨one_saved (one_saved a.one (by decide)) (by decide),
      one_saved (one_saved a.neg (by decide)) (by decide),a.space⟩
  obtain ⟨_,val,le⟩ := d.value p.toStable c ai ak si sk
  have fit := c.fits (z:=xs i k) (by have := d.size _ si k (by omega);omega)
  refine ⟨_,_,.store zero_read (var_read ai) (var_read ak) val,
    ⟨p.toStable.store _ _ _,?_,?_⟩,by omega⟩
  · intro j hj l hl
    rw [read_put _ _ _ small_zero (vi.down (Nat.le_of_lt hj)) (a.width.small.down (Nat.le_of_lt hl)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.past _ hj _ hl
  intro l hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
  · rw [read_put _ _ _ small_zero vi (vk.down (Nat.le_of_lt lt)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.cur _ lt
  exact written small_zero vi vk fit

theorem Wrote.row (p : Wrote old h n i 0 xs) (a : Header ρ n m) (d : Exact e old n m xs L)
    (si : i≤m) (k : Nat) (sk : k≤n+1) :
    ∃ h' q, Steps h (bind ρ .old i) .dig (cell e) k h' q ∧
      Wrote old h' n i k xs ∧ q≤1+(L+7)*k := by
  induction k with
  | zero => exact ⟨_,_,.start,p,by omega⟩
  | succ k ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.step a d si (by omega)
    exact ⟨_,_,.step r (a.width.small.down (by omega)) more,done,by rw [Nat.mul_succ];omega⟩

theorem Exact.steps (a : Header ρ n m) (d : Exact e old n m xs L) (i : Nat) (si : i≤m+1) :
    ∃ h q, Steps old ρ .old (fill e) i h q ∧ Wrote old h n i 0 xs ∧
      q≤1+(7+(L+7)*(n+1))*i := by
  induction i with
  | zero => exact ⟨_,_,.start,⟨Stable.refl,by simp,by simp⟩,by omega⟩
  | succ i ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.row a d (by omega) _ (Nat.le_refl _)
    refine ⟨_,_,.step r (a.count.small.down (by omega))
      (.loop (var_read (one_saved a.width (by decide))) more),
      ⟨done.toStable,?_,by simp⟩,by rw [Nat.mul_succ];omega⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact done.past _ lt
    exact done.cur

theorem Exact.execute (a : Header ρ n m) (d : Exact e old n m xs L) :
    ∃ h q, Exec old ρ (draw e) h q ∧ Stable old h ∧
      (∀i≤m, WordAt h n i (xs i)) ∧ q≤4+(7+(L+7)*(n+1))*(m+1) := by
  obtain ⟨_,_,r,write,le⟩ := d.steps a _ (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read a.count) r,write.toStable,
    fun _ hi => ⟨a.count.small.down (Nat.le_succ_of_le hi),write.past _ (Nat.lt_succ_of_le hi),d.size _ hi⟩,
    by omega⟩

#print axioms Exact.execute
end Write
end WordRAM.Native.Low32
