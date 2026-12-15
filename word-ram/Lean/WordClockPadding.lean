import WordClockSortExact
namespace WordAudit.Clock
open WordClockTrace
set_option maxHeartbeats 400000

/-- Native scan emits a label unless equal to the previous label. -/
def trim (name:Nat→Nat) : Nat→List Nat→List Nat
  | _,[]=>[]
  | k,i::xs=>if name i=k then trim name k xs else i::trim name (name i) xs

theorem trim_sub (name:Nat→Nat) (k:Nat) (xs:List Nat) :
    (trim name k xs).Sublist xs:=by
  induction xs generalizing k with
  | nil=>exact .slnil
  | cons i xs ih=>
    rw [trim]; split
    · exact (ih k).cons _
    exact (ih _).cons_cons _

theorem trim_mem (name:Nat→Nat) (k:Nat) (xs:List Nat) (j:Nat)
    (ne:name j≠k) (m:j∈xs) (inj:∀i∈xs,name j=name i→j=i):j∈trim name k xs:=by
  induction xs generalizing k with
  | nil=>simp at m
  | cons i xs ih=>
    rw [trim]
    rcases List.mem_cons.mp m with rfl|mm
    · simp [ne]
    split
    · exact ih _ ne mm (fun i h=>inj _ (by simp [h]))
    next no=>
      by_cases h:j=i
      · exact List.mem_cons.mpr (.inl h)
      by_cases h':name j=name i
      · exact False.elim (h (inj i List.mem_cons_self h'))
      exact List.mem_cons.mpr (.inr (ih _ h' mm (fun z hz=>inj _ (by simp [hz]))))

variable {name:Nat→Nat} {S:Nat→Nat→Prop} {xs:List Nat}

theorem trim_off (a:∀ i∈xs,∀j∈xs,S i j→S j i→i=j)
    (p:xs.Pairwise S) (i:Nat) (s:∀j∈xs,S i j)
    (a':∀j∈xs,S j i→j=i): i∉trim name (name i) xs:=by
  induction xs with
  | nil=>simp [trim]
  | cons j xs ih=>
    rw [trim]; split
    · exact ih (fun x hx y hy=>a x (by simp [hx]) y (by simp [hy]))
        (List.pairwise_cons.mp p).2 (fun z h=>s z (by simp [h])) (fun z h=>a' z (by simp [h]))
    next no =>
      intro m
      rcases List.mem_cons.mp m with e|h
      · exact no (congrArg name e.symm)
      have off:=a' j List.mem_cons_self ((List.pairwise_cons.mp p).1 _ ((trim_sub _ _ _).subset h))
      exact no (congrArg name off)

theorem trim_nodup (k:Nat) (a:∀ i∈xs,∀j∈xs,S i j→S j i→i=j)
    (p:xs.Pairwise S) : (trim name k xs).Nodup:=by
  induction xs generalizing k with
  | nil=>simp [trim]
  | cons i xs ih=>
    have t:=List.pairwise_cons.mp p
    have tail:=ih (a:=fun x hx y hy=>a x (by simp [hx]) y (by simp [hy])) (p:=t.2)
    rw [trim];split
    · exact tail _
    exact List.nodup_cons.mpr ⟨trim_off (fun x hx y hy=>a x (by simp [hx]) y (by simp [hy]))
      t.2 i t.1 (fun j mj e=>a j (by simp [mj]) i List.mem_cons_self e (t.1 _ mj)),tail _⟩


def pad (xs:List Nat) (i n:Nat) := xs++List.replicate n i

theorem pad_mem (i:Nat) (hi:i∈xs) (n j:Nat) : j∈pad xs i n ↔ j∈xs:=by
  simp only [pad,List.mem_append,List.mem_replicate]
  exact ⟨fun e=>e.elim id (fun h=>h.2.symm ▸ hi),.inl⟩

theorem pad_order (i:Nat) (ps:List Nat) (nd:(ps++[i]).Nodup) (n:Nat):
    (pad (ps++[i]) i n).Pairwise (fun j k=>(ps++[i]).idxOf j≤(ps++[i]).idxOf k):=by
  have h:=ranking _ nd
  have g:=List.pairwise_append.mp h
  apply List.pairwise_append.mpr
  refine ⟨h.imp fun x=>Nat.le_of_lt x,?_,?_⟩
  · induction n with
    | zero=>simp
    | succ n ih=>
      rw [List.replicate_succ,List.pairwise_cons]
      exact ⟨fun z m=>by rw [(List.mem_replicate.mp m).2];exact Nat.le_refl _,ih⟩
  intro a ma b mb
  rw [(List.mem_replicate.mp mb).2]
  rcases List.mem_append.mp ma with c|c
  · exact Nat.le_of_lt (g.2.2 a c i (by simp))
  rw [List.mem_singleton.mp c];exact Nat.le_refl _

theorem pad_sorted (le:Nat→Nat→Bool)
    (tr : ∀ a b c, le a b → le b c → le a c) (total:∀ i j,le i j || le j i)
    (d i k n : Nat) (ps:List Nat)
    (fit : (pad (ps++[i]) i n).length≤2^d) (nd:(ps++[i]).Nodup)
    (inj:∀a∈ps++[i],∀b∈ps++[i], name a=name b→a=b)
    (nz:∀a∈ps++[i],name a≠k):
    trim name k (sort le d (pad (ps++[i]) i n)).1=(ps++[i]).mergeSort le:=by
  let xs:=ps++[i]
  let u:=pad xs i n
  let rank:=fun a=>xs.idxOf a
  let S:=fun a b=>le a b=true ∧ (le b a→rank a≤rank b)
  have m (j:Nat): j∈u ↔ j∈xs:=pad_mem i (by simp [xs]) n j
  have anti (a:Nat) (ma:a∈xs) (b:Nat) (mb:b∈xs) (p:S a b) (q:S b a):a=b:=by
    have h:xs.idxOf a=xs.idxOf b:=Nat.le_antisymm (p.2 q.1) (q.2 p.1)
    have get (i:Nat) (mi:i∈xs): xs[xs.idxOf i]?=some i:=by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mi),List.getElem_idxOf]
    have t:=get _ ma
    rw [h,get _ mb] at t
    exact (Option.some.inj t).symm
  let v:=(sort le d u).1
  have h:=sorted le tr total d u fit
  have vv (j:Nat):j∈v ↔ j∈xs:=h.1.mem_iff.trans (m j)
  have a:v.Pairwise S:=h.2.1.and (tieOrder le rank tr total d u fit (pad_order i ps nd n))
  have b:(xs.mergeSort le).Pairwise S:=by
    have eq:∀zs:List Nat,zs.filter (fun _=>true)=zs:=fun _=>List.filter_eq_self.mpr (fun _ _=>rfl)
    have t:=tieSort rank le (fun _=>true) tr total xs (by rw [eq];exact (ranking xs nd).imp fun p=>Nat.le_of_lt p)
    simp only [eq] at t
    exact (List.pairwise_mergeSort tr total xs).and t
  have w:=trim_sub name k v
  have inc (j:Nat):j∈trim name k v→j∈xs:=fun h=>(vv _).mp (w.subset h)
  have perm:(trim name k v).Perm xs:=by
    apply List.perm_ext_iff_of_nodup (trim_nodup k (fun i mi j mj=>anti _ ((vv _).mp mi) _ ((vv _).mp mj)) a) nd |>.mpr
    intro j
    exact ⟨inc j,fun mj=>trim_mem _ _ _ _ (nz j mj) ((vv _).mpr mj) (fun y hy=>inj j mj y ((vv _).mp hy))⟩
  exact List.Perm.eq_of_pairwise (fun i j mi mj=>anti i (inc i mi) j (List.mem_mergeSort.mp mj))
    (a.sublist w) b (perm.trans (List.mergeSort_perm xs le).symm)

#print axioms pad_sorted
end WordAudit.Clock
