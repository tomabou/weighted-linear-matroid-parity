import PortPivotSeries
import PortForcedMatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The *order returned by the degree-one algorithm*, not just some
permutation of its matching, is safe on the changing ambient board.
Only active rows by active columns stay equal to the immutable
matrix; ambient rows and columns are not assumed to remain fixed.
-/
namespace PortPivotPeel
open Lean.Grind ParityNonzero PortForcedMatch PortPivotSeries
open StencilPivotQueue (Pairs)
open FiveStore (Mat)
variable {F : Type} [Field F] [DecidableEq F] {N k i : Nat} {A B : Mat F}
  {R C S T : List Nat} {m : Nat → Nat} {xs : Pairs}

def Agrees (A B : Mat F) (S T : List Nat) :=
  ∀ i, i∈S → ∀ j, j∈T → B i j=A i j

theorem after (w : Only A R C m) (p : Window m R S T) (hi : i∈S)
    (single : degree A i T=1) (eq : Agrees A B S T) :
    Agrees A (FiveGraft.pivot B i (m i)) (S.erase i) (T.erase (m i)) := by
  intro r hr j hj
  have row := p.rows.mem_erase_iff.mp hr
  have col := p.cols.mem_erase_iff.mp hj
  have zero := forced_column w p hi single j hj
  rw [FiveGraft.pivot,if_neg row.1,if_neg col.1,ParityBud.schur,eq r row.2 j col.2,
    eq i hi j col.2,zero,Field.div_eq_mul_inv,Semiring.zero_mul,Semiring.zero_mul]
  grind

theorem goLegal (nd : (R++C).Nodup) (w : Only A R C m)
    (bounded : ∀ v, v∈R++C → v<N) (p : Window m R S T) (eq : Agrees A B S T)
    (answer : go A S.length (counts A S T) T=some (xs,k)) : Legal N B xs := by
  generalize size : S.length=n at answer
  induction n using Nat.strongRecOn generalizing S T B xs k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [go] at answer
      cases answer;exact True.intro
    | succ n =>
      have alive : ∃ i,i∈S := by
        cases S with
        | nil => simp at size
        | cons i S => exact ⟨i,List.mem_cons_self⟩
      obtain ⟨r,hr,left,one⟩ := chosenRow nd w p alive
      have right := chosenCol w p hr one
      have hc := col_live p hr
      have count := nextCounts (A:=A) (i:=r) p.rows hc
      have sz : (S.erase r).length=n := by rw [List.length_erase_of_mem hr,size];omega
      obtain ⟨ys,l,h,_,_⟩ := peel nd w (slide p hr)
      rw [sz] at h
      simp only [go,left,bind,pure,Option.bind_some,right,count,h] at answer
      cases answer
      have edge := w.1.row r (p.sub hr)
      rw [Legal]
      refine ⟨bounded r (List.mem_append.mpr (.inl (p.sub hr))),
        bounded _ (List.mem_append.mpr (.inr edge.1)),?_,?_⟩
      · rw [eq r hr _ hc];exact edge.2.2
      exact ih n (by omega) (slide p hr) (after w p hr one eq) sz h

theorem valid (nd : (R++C).Nodup) (w : Only A R C m)
    (bounded : ∀ v, v∈R++C → v<N) (answer : solve A R C=some (xs,k)) :
    Legal N A xs := by
  obtain ⟨ys,l,h,_,_⟩ := peel nd w (PortForcedMatch.begin nd w)
  rw [solve,h,Option.map_some] at answer
  cases answer
  exact goLegal nd w bounded (PortForcedMatch.begin nd w) (fun _ _ _ _ => rfl) h

theorem exact (nd : (R++C).Nodup) (w : Only A R C m)
    (bounded : ∀ v, v∈R++C → v<N) :
    ∃ xs probes, solve A R C=some (xs,probes) ∧
      xs.Perm (R.map (fun i => (i,m i))) ∧ probes≤3*R.length^2 ∧ Legal N A xs := by
  obtain ⟨xs,k,found,perm,limit⟩ := PortForcedMatch.exact nd w
  exact ⟨xs,k,found,perm,limit,valid nd w bounded found⟩

#print axioms after
#print axioms goLegal
#print axioms valid
#print axioms exact
end PortPivotPeel
