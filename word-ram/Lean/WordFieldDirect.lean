import WordAliasInit
namespace WordRAM.Native.Virtual.Direct
open Ordinary WordGram ParityCode ParityPrice Lean.Grind
open WordRAM.Alias (Registry)
set_option maxHeartbeats 450000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {b m n i d:Nat} {h:Mem b} {ρ:Env b}

def one : Cmd :=
  .both (.store .label .zero (.reg .ti) .zero (.reg .ti))
    (.store .coeff .zero (.reg .ti) .zero .zero)
def code : Cmd := .both flagger (.loop .ti (.reg .hit) one)
def init (h:Mem b) : Nat→Mem b
  | 0=>flags h 4
  | n+1=>bindRow (init h n) n n 0

theorem build (h:Mem b) (size:Small b 8) (unit:atReg ρ .old 1)
    (four:atReg ρ .terms 4) (hit:atReg ρ .hit m) :
    Exec h ρ code (init h m) (80+(4+m*13)) := by
  have aux (n:Nat) (hn:n≤m) :
      Steps (flags h 4) ρ .ti one n (init h n) (1+n*13):=by
    induction n with
    | zero =>exact .start
    | succ n ih =>
      have lo:Small b n:=hit.small.down (by omega)
      have key:atReg (bind ρ .ti n) .ti n:=by simp [atReg,bind,decode (nat_fits lo)]
      rw [show 1+(n+1)*13=1+n*13+(5+5)+3 by omega]
      exact .step (ih (by omega)) lo (.both (.store zero_read (var_read key) zero_read (var_read key))
        (.store zero_read (var_read key) zero_read zero_read))
  rw [show 4+m*13=1+(1+m*13)+2 by omega]
  exact .both (flagRun h size unit four) (.loop (var_read hit) (aux m (Nat.le_refl _)))

theorem valid (h:Mem b) (sm:Small b 8) (size:Small b m) (pos:0<m) :
    Registry (init h m) id (fun _=>0) m m := by
  have aux (n:Nat) (hn:n≤m) (z:0<n) : Registry (init h n) id (fun _=>0) n m := by
    induction n with
    | zero=>omega
    | succ n ih =>
      by_cases mid:n=0
      · subst n
        have a:Registry (flags h 4) id (fun _=>0) 1 m:=flags_ok _ sm
        refine ⟨sm.down (by decide),?_,fun _ l r=>by omega,fun _ l r=>by omega⟩
        intro i lo hi
        have ne:(idx b i).val≠0:=by rw [idx_eq (sm.down (by omega))];omega
        simpa only [init,bindRow,get,put,ne,and_false,ite_false] using a.flags _ lo hi
      have z:=push (ih (by omega) (by omega)) (by omega) (size.down hn) size (l:=n) (by omega) pos
      have left:assign id n n=id:=by funext i;unfold assign;split <;>simp_all
      have right:assign (fun _=>0) n 0=(fun _=>0):=by funext i;simp [assign]
      rw [left,right] at z
      exact z
  exact aux m (Nat.le_refl _) pos

theorem preserved (h:Mem b) (n:Nat) (a:Bank) (x:a≠.label) (y:a≠.coeff) :
    init h n a=h a:=by
  induction n with
  | zero =>
    have v (k:Nat):flags h k a=h a:=by
      induction k with
      | zero=>rfl
      | succ k ih=>funext i j z;simp [flags,put,x,ih]
    exact v 4
  | succ n ih=>funext i j z;simp [init,bindRow,put,x,y,ih]
#print axioms build
#print axioms valid
end WordRAM.Native.Virtual.Direct
