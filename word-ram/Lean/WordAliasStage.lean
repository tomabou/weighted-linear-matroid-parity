import WordAliasScan
import WordCPUStage

namespace WordRAM.Alias
open WordGram Native Ordinary ParityCode Lean.Grind
variable {b f m n a k:Nat} {h:Mem b} {L R:Nat→Nat} {xs:Terms Nat} {σ:State b f}

structure Registry (h:Mem b) (L R:Nat→Nat) (n m:Nat) : Prop where
  slots:Small b n
  flags:∀ t,0<t → t<8 → (get h .label 0 0 t=0 ↔ t%2=1)
  left:∀ i,0<i → i<n → L i<m ∧ get h .label 0 i 0=L i
  right:∀ i,0<i → i<n → R i<m ∧ get h .coeff 0 i 0=R i

theorem unchanged (bank:Bank) (xs:Args) (h:Mem b) (σ:State b f) {i j:Nat}
    (si:Small b i) (sj:Small b j) (nz:0<i ∨ 0<j) :
    get (stage σ h xs) bank 0 i j=get h bank 0 i j := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have ne:¬ ((idx b i).val=0 ∧ (idx b j).val=0):=by rw [idx_eq si,idx_eq sj];omega
    simpa only [stage,get,place,put,ne,and_false,ite_false]  using ih

theorem Registry.keep (p:Registry h L R n m) (σ:State b f) (xs:Args)
    (s:Small b 8) : Registry (stage σ h xs) L R n m := by
  refine ⟨p.slots,?_,?_,?_⟩
  · intro t lo hi
    rw [unchanged _ _ _ _ small_zero (s.down (by omega)) (by omega)]
    exact p.flags _ lo hi
  · intro i lo hi
    rw [unchanged _ _ _ _ (p.slots.down (by omega)) small_zero (by omega)]
    exact p.left _ lo hi
  intro i lo hi
  rw [unchanged _ _ _ _ (p.slots.down (by omega)) small_zero (by omega)]
  exact p.right _ lo hi

def expand {X:Type} (L R:X→X) : Terms X → Terms X
  | []=>[]
  | (i,c)::xs=>(L i,c)::(R i,c)::expand L R xs

theorem span {X:Type} (L R:X→X) (xs:Terms X) : (expand L R xs).length=2*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [expand,List.length_cons,ih];omega

theorem resolve_double (σ:State b f) (xs:Args) :
    resolve σ (expand id id xs)=expand id id (resolve σ xs):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [resolve,expand,List.map_cons] at *;rw [ih];rfl

theorem Registry.convert (p:Registry h L R n m)
    (pack:WordRAM.Packed h n a (expand id id xs))
    (live:∀ x∈xs,0<x.1) (size:xs.length≤4) : Packed h m a (expand L R xs) := by
  induction xs with
  | nil=>exact .nil
  | cons x xs ih=>
    obtain ⟨i,z⟩:=x
    obtain ⟨pos,tail⟩:=List.forall_mem_cons.mp live
    change 0<i at pos
    rw [List.length_cons] at size
    rw [expand] at pack
    cases pack with
    | cons prev hi az lab co =>
      cases prev with
      | cons back _ _ lab' co'=>
        simp only [List.length_cons,span,id_eq] at lab co lab' co' hi
        rw [expand]
        refine .cons (.cons (ih back tail (by omega)) (p.right i pos hi).1 az ?_ ?_)
          (p.left i pos hi).1 az ?_ ?_
        · rw [span]
          refine second lab' ?_ (p.right i pos hi).2
          by_cases e:2*xs.length=0
          · rw [e] at lab' ⊢
            rw [lab'];omega
          rw [ne_eq,p.flags (2*xs.length) (by omega) (by omega)]
          omega
        · rw [span];exact co'
        · rw [List.length_cons,span]
          exact first lab ((p.flags _ (by omega) (by omega)).mpr (by omega)) (p.left i pos hi).2
        rw [List.length_cons,span];exact co

theorem Registry.stage (p:Registry h L R n m) (σ:State b f) (op:Args)
    (small:Small b 8) (le:op.length≤4)
    (active:∀ e∈op, 0<labelAt σ e.1 ∧ labelAt σ e.1<n ∧ e.2.natAbs≤1) :
    Packed (Native.stage σ h (expand id id op)) m 1 (expand L R (resolve σ op)) := by
  apply (p.keep σ _ small).convert
  · rw [←resolve_double]
    refine staged _ _ (small.down (by rw [span];omega)) (small.down (by decide)) ?_
    induction op with
    | nil=>simp [expand]
    | cons x xs ih=>
      obtain ⟨head,tail⟩:=List.forall_mem_cons.mp active
      simp only [expand,List.forall_mem_cons,id_eq]
      exact ⟨head.2,head.2,ih (by rw [List.length_cons] at le;omega) tail⟩
  · intro e he
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp he
    exact (active i mi).1
  simpa [resolve]

#print axioms Registry.stage
end WordRAM.Alias


