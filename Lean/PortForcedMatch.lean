import ParityAcyclic
import FiveScanCost

/-! Recover the unique full-support perfect matching without scalar
field inversion. Row degrees are maintained by reading only the
deleted column. The row list doubles as a scan queue; finding a degree
one row does not query A. The counter below counts probes, not yet
address lookups or code in the fixed controller. -/
namespace PortForcedMatch
open Lean.Grind ParityNonzero

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]

def lit (A : V → V → F) (i j : V) : Bool := decide (A i j≠0)
def degree (A : V → V → F) (i : V) (C : List V) : Nat := (C.filter (lit A i)).length
def counts (A : V → V → F) (R C : List V) := R.map (fun i => (i,degree A i C))
def counter (A : V → V → F) (j : V) (v : V × Nat) :=
  (v.1, v.2 - (lit A v.1 j).toNat)
def update (A : V → V → F) (i j : V) (rows : List (V × Nat)) :=
  (rows.filter (fun r => r.1 != i)).map (counter A j)

def go (A : V → V → F) : Nat → List (V × Nat) → List V → Option (List (V × V) × Nat)
  | 0,_,_ => some ([],0)
  | k+1,rows,cols => do
    let r ← rows.find? (fun e => e.2 == 1)
    let c ← cols.find? (lit A r.1)
    let (ans,fee) ← go A k (update A r.1 c rows) (cols.erase c)
    pure ((r.1,c)::ans,fee+rows.length+cols.length)

def solve (A : V → V → F) (R C : List V) :=
  (go A R.length (counts A R C) C).map (fun x => (x.1,x.2+R.length*C.length))

variable {A : V → V → F} {R C S T : List V} {m : V → V} {i j : V}

theorem count_erase (hj : j∈T) :
    degree A i (T.erase j) = degree A i T - (lit A i j).toNat := by
  have perm := (List.perm_cons_erase hj).filter (lit A i)
  have e := perm.length_eq
  unfold degree
  cases h : lit A i j
  · rw [List.filter_cons_of_neg (by rw [h]; decide)] at e
    simp [e]
  · rw [List.filter_cons_of_pos h,List.length_cons] at e
    simp [e]

theorem nextCounts (nd : S.Nodup) (hj : j∈T) :
    update A i j (counts A S T) = counts A (S.erase i) (T.erase j) := by
  rw [nd.erase_eq_filter]
  simp only [counts,update,List.filter_map,List.map_map,Function.comp_def, counter]
  apply List.map_congr_left
  intro r hr
  rw [count_erase hj]

structure Window (m : V → V) (R S T : List V) : Prop where
  sub : S ⊆ R
  rows : S.Nodup
  cols : T.Nodup
  paired : T.Perm (S.map m)

omit [DecidableEq V] in
theorem nodup_image (nd : R.Nodup) (inj : ∀ x ∈ R, ∀ y ∈ R, m x=m y → x=y) :
    (R.map m).Nodup := by
  induction R with
  | nil => simp
  | cons r rs ih =>
    have d := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d.2 (fun x hx y hy e =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) e)⟩
    intro h
    obtain ⟨s,hs,e⟩ := List.mem_map.mp h
    exact d.1 ((inj s (List.mem_cons_of_mem _ hs) r List.mem_cons_self e) ▸ hs)

omit [DecidableEq F] in
theorem begin (nd : (R++C).Nodup) (w : Only A R C m) : Window m R R C := by
  have rows := (List.nodup_append.mp nd).1
  have cols := (List.nodup_append.mp nd).2.1
  have inj : (R.map m).Nodup := nodup_image rows (fun x hx y hy eq =>
    ((w.1.row x hx).2.1.symm.trans (congrArg m eq)).trans (w.1.row y hy).2.1)
  have left : R.map m ⊆ C := by
    intro a h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact (w.1.row r hr).1
  have right : C ⊆ R.map m := by
    intro a ha
    exact List.mem_map.mpr ⟨m a,(w.1.col a ha).1,(w.1.col a ha).2⟩
  exact ⟨fun _ h => h,rows,cols,ParityAcyclic.full inj left (FiveScanCost.capacity cols right)⟩

omit [DecidableEq V] in
theorem col_live (p : Window m R S T) (hi : i∈S) : m i∈T :=
  p.paired.mem_iff.mpr (List.mem_map.mpr ⟨_,hi,rfl⟩)

theorem slide (p : Window m R S T) (hi : i∈S) :
    Window m R (S.erase i) (T.erase (m i)) := by
  refine ⟨fun _ h => p.sub (List.mem_of_mem_erase h),p.rows.erase _,p.cols.erase _,?_⟩
  have e : T.Perm (m i :: (S.erase i).map m) :=
    p.paired.trans ((List.perm_cons_erase hi).map m)
  exact ((List.perm_cons_erase (col_live p hi)).symm.trans e).cons_inv

theorem one_row (d : (R++C).Nodup) (w : Only A R C m)
    (p : Window m R S T) (h : ∃ i,i∈S) :
    ∃ r ∈ S, degree A r T = 1 := by
  obtain ⟨i,hi,only⟩ := ParityAcyclic.sink d w p.sub p.rows h
  have e : (T.filter (lit A i)).Nodup := p.cols.filter _
  have mem : m i∈T.filter (lit A i) := by
    exact List.mem_filter.mpr ⟨col_live p hi,decide_eq_true (w.1.row i (p.sub hi)).2.2⟩
  have sub : ∀ j ∈ T.filter (lit A i), j=m i := by
    intro j hj
    obtain ⟨jM,nz⟩ := List.mem_filter.mp hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (p.paired.mem_iff.mp jM)
    rw [only z hz (of_decide_eq_true nz)]
  have nodup : (T.filter (lit A i)).erase (m i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    exact (e.mem_erase_iff.mp hj).1 (sub j (List.mem_of_mem_erase hj))
  have len := (List.perm_cons_erase mem).length_eq
  rw [nodup,List.length_cons,List.length_nil] at len
  exact ⟨i,hi,len⟩

theorem chosenRow (d : (R++C).Nodup) (w : Only A R C m)
    (p : Window m R S T) (h : ∃ i,i∈S) :
    ∃ r∈S, (counts A S T).find? (fun e => e.2 == 1) = some (r,degree A r T) ∧ degree A r T=1 := by
  obtain ⟨i,hi,good⟩ := one_row d w p h
  cases e : (counts A S T).find? (fun z => z.2 == 1) with
  | none =>
    have no := List.find?_eq_none.mp e (i,degree A i T) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    simp [good] at no
  | some v =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have ok : ((r,degree A r T).2 == 1) = true := List.find?_some (p:=fun a : V × Nat => a.2 == 1) e
    exact ⟨r,hr,rfl,beq_iff_eq.mp ok⟩

theorem chosenCol (w : Only A R C m) (p : Window m R S T) (hi : i∈S)
    (single : degree A i T=1) :
    T.find? (lit A i) = some (m i) := by
  have hm := col_live p hi
  have edge := (w.1.row i (p.sub hi)).2.2
  have mem : m i∈T.filter (lit A i) := List.mem_filter.mpr ⟨hm,decide_eq_true edge⟩
  cases e : T.find? (lit A i) with
  | none => exact False.elim ((List.find?_eq_none.mp e _ hm) (decide_eq_true edge))
  | some j =>
    have hj := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some e,List.find?_some e⟩
    have perm := List.perm_cons_erase mem
    have len := perm.length_eq
    change (T.filter (lit A i)).length=1 at single
    rw [single,List.length_cons] at len
    have nil : (T.filter (lit A i)).erase (m i) = [] := List.length_eq_zero_iff.mp (by omega)
    have e' := perm.mem_iff.mp hj
    simp [nil] at e'
    rw [e']

theorem peel (d : (R++C).Nodup) (w : Only A R C m)
    (p : Window m R S T) :
    ∃ answer fee, go A S.length (counts A S T) T=some (answer,fee) ∧
      answer.Perm (S.map (fun r => (r,m r))) ∧ fee≤2*S.length^2 := by
  generalize elen : S.length = n
  induction n using Nat.strongRecOn generalizing S T with
  | ind n ih =>
    cases n with
    | zero =>
      have em := List.length_eq_zero_iff.mp elen
      subst S
      exact ⟨[],0,rfl,.refl _,by omega⟩
    | succ n =>
      have live : ∃ i,i∈S := by
        cases S with
        | nil => simp at elen
        | cons i S => exact ⟨i,List.mem_cons_self⟩
      obtain ⟨r,hr,left,single⟩ := chosenRow d w p live
      have right := chosenCol w p hr single
      have hc := col_live p hr
      have count := nextCounts (A:=A) (i:=r) p.rows hc
      have sz : (S.erase r).length=n := by rw [List.length_erase_of_mem hr,elen];omega
      obtain ⟨a,f,hf,hp,hcost⟩ := ih n (by omega) (slide p hr) sz
      have el : T.length=S.length := by simpa using p.paired.length_eq
      refine ⟨(r,m r)::a,f+(counts A S T).length+T.length,?_,?_,?_⟩
      · simp only [go,left,bind,pure,Option.bind_some,right,count,hf]
      · exact (hp.cons _).trans (((List.perm_cons_erase hr).map (fun r => (r,m r))).symm)
      · simp only [counts,List.length_map,el,elen,sz] at *
        rw [Nat.pow_succ,Nat.pow_one,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
        rw [Nat.pow_two] at hcost
        omega

theorem exact (d : (R++C).Nodup) (w : Only A R C m) :
    ∃ pairs probes, solve A R C=some (pairs,probes) ∧
      pairs.Perm (R.map (fun i => (i,m i))) ∧ probes≤3*R.length^2 := by
  have frame := begin d w
  obtain ⟨a,j,e,ok,fee⟩ := peel d w frame
  have same : C.length=R.length := by simpa using frame.paired.length_eq
  refine ⟨a,j+R.length*C.length,by rw [solve,e];rfl,ok,?_⟩
  rw [same,←Nat.pow_two]
  omega

theorem forced_column (w : Only A R C m) (p : Window m R S T) (hi : i∈S)
    (single : degree A i T=1) :
    ∀ j∈T.erase (m i), A i j=0 := by
  intro j hj
  have live := col_live p hi
  have mine : m i∈T.filter (lit A i) :=
    List.mem_filter.mpr ⟨live,decide_eq_true (w.1.row i (p.sub hi)).2.2⟩
  have h := (List.perm_cons_erase mine)
  have size := h.length_eq
  change (T.filter (lit A i)).length = 1 at single
  rw [single,List.length_cons] at size
  have nil : (T.filter (lit A i)).erase (m i)=[] := List.length_eq_zero_iff.mp (by omega)
  apply Classical.byContradiction
  intro nz
  have f : j∈T.filter (lit A i) := List.mem_filter.mpr ⟨List.mem_of_mem_erase hj,decide_eq_true nz⟩
  have equal := h.mem_iff.mp f
  rw [nil,List.mem_singleton] at equal
  exact (p.cols.mem_erase_iff.mp hj).1 equal

/-- The pivot leaves the surviving submatrix unchanged, not the ambient
board. As usual the builder still charges the full ambient update. -/
theorem minor_unchanged (w : Only A R C m) (p : Window m R S T) (hi : i∈S)
    (single : degree A i T=1) (hj : j∈T.erase (m i)) (r : V) :
    A r j - (A r (m i) / A i (m i)) * A i j = A r j := by
  have zero := forced_column w p hi single j hj
  rw [zero,Semiring.mul_zero]; grind

#print axioms exact
#print axioms minor_unchanged
end PortForcedMatch
