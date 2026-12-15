import WordAuditFrozen
import WordGaugeClass
namespace WordAudit.Radix
open WordRAM
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
variable {m n i j x y b d:Nat} {h u t:Mem b} {ρ:Env b}
  {R X:Nat→Nat} {A:Nat→Nat→Int}

def total (X:Nat→Nat) : Nat→Nat→Nat
  | 0,_=>0
  | n+1,k=>total X n k+(if X n=k then 1 else 0)

def below (X:Nat→Nat) : Nat→Nat→Nat
  | 0,_=>0
  | n+1,k=>below X n k+(if X n<k then 1 else 0)

theorem count (X:Nat→Nat) (m k:Nat) : total X m k≤m ∧ below X m k≤m := by
  induction m with
  | zero=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih=>rw [total,below];split <;> split <;> omega

theorem monotone (X:Nat→Nat) (m:Nat) (le:x≤y) : below X m x≤below X m y := by
  induction m with
  | zero=>exact Nat.le_refl _
  | succ n ih=>simp only [below];split <;> split <;> omega

theorem scan (X:Nat→Nat) (m k:Nat) : below X m (k+1)=below X m k+total X m k := by
  induction m with
  | zero=>rfl
  | succ n ih=>
    simp only [below,total,ih]
    split <;> split <;> split <;> omega

theorem first (X:Nat→Nat) (m:Nat) : below X m 0=0 := by
  induction m with
  | zero=>rfl
  | succ n ih=>simp [below,ih]

theorem used (X:Nat→Nat) (lt:i<m) : 0<total X m (X i) := by
  induction m with
  | zero=>omega
  | succ n ih=>
    rw [total]
    by_cases e:i=n
    · rw [e,ite_eq_left rfl];omega
    exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_add_right _ _)

theorem bounded (X:Nat→Nat) (lt:i<m) : below X m (X i)<m := by
  have h:=(count X m (X i+1)).2
  rw [scan] at h
  have :=used X lt
  omega

theorem strict (X:Nat→Nat) (lt:i<m) :
    below X m (X j)≤below X m (X i) ↔ X j≤X i := by
  refine ⟨fun e=>?_,monotone _ _⟩
  by_cases h:X j≤X i
  · exact h
  have small:=monotone X m (show X i+1≤X j by omega)
  rw [scan] at small
  have :=used X lt
  omega

def bucket (A:Nat→Nat→Int) (R:Nat→Nat) (m d i:Nat) :=
  (A i d+2).toNat*m+R i

def radix (A:Nat→Nat→Int) (m:Nat) : Nat→Nat→Nat
  | 0,_=>0
  | d+1,i=>
    let X:=bucket A (radix A m d) m d
    below X m (X i)

theorem narrow (A:Nat→Nat→Int) (d:Nat) (lt:i<m) : radix A m d i<m := by
  cases d with
  | zero=>rw [radix];omega
  | succ=>rw [radix];exact bounded _ lt

theorem in_range (rows:∀i<m,ParityRoute.small (A i))
    (rank:∀i<m,R i<m) (d:Nat) (lt:i<m) : bucket A R m d i<5*m := by
  have h:=rows _ lt d
  have q:=Nat.mul_le_mul_right m (show (A i d+2).toNat≤4 by omega)
  have :=rank _ lt
  unfold bucket
  omega

theorem lex (a f:Nat→Int) (n:Nat) (ha:ParityRoute.small a) (hf:ParityRoute.small f) :
    grade (n+1) a≤grade (n+1) f ↔
      a n<f n ∨ a n=f n ∧ grade n a≤grade n f := by
  let diff:=fun i=>a i-f i
  have test (n:Nat) : WordGram.lexSign diff (List.range n).reverse≠.gt ↔
      grade n a≤grade n f := by
    have bits:WordTags.small32 diff (List.range n).reverse:=by
      intro i _
      have:=ha i;have:=hf i
      unfold diff;omega
    rw [WordTags.radix_agrees _ _ bits,WordRadixTrace.horner_reverse,WordRadixTrace.sign32_ne_gt]
    unfold diff grade
    rw [subcode]
    omega
  rw [←test (n+1),←test n,List.range_succ,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,
    WordGram.lexSign]
  unfold diff
  split
  next h=>simp [show a n=f n by omega]
  split <;> simp <;> omega

theorem ordered (rows:∀i<m,ParityRoute.small (A i)) (hi:i<m) (hj:j<m) (d:Nat) :
    radix A m d i≤radix A m d j ↔ grade d (A i)≤grade d (A j) := by
  induction d with
  | zero=>exact ⟨fun _=>Int.le_refl _,fun _=>Nat.le_refl _⟩
  | succ d ih=>
    rw [radix,radix,strict _ hj,lex _ _ _ (rows _ hi) (rows _ hj),←ih]
    have first:=rows _ hi d
    have second:=rows _ hj d
    have left:=narrow A d hi
    have right:=narrow A d hj
    unfold bucket
    rcases Int.lt_trichotomy (A i d) (A j d) with lt|eq|lt
    · have e:=Nat.mul_le_mul_right m (show (A i d+2).toNat+1≤(A j d+2).toNat by omega)
      rw [Nat.succ_mul] at e
      omega
    · rw [eq];omega
    have e:=Nat.mul_le_mul_right m (show (A j d+2).toNat+1≤(A i d+2).toNat by omega)
    rw [Nat.succ_mul] at e
    omega

#print axioms ordered
end WordAudit.Radix
