import PortDeadlineTable

/-! Concrete complete heap with breadth-first addresses. Its generated
parent table matches the full binary layout used in the controller proof. -/
namespace PortDeadlineHeap
open Lean.Grind
open PortDeadlineModel (HeapLayout)
open PortDeadlineTree (Route)
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false

/-- Heap labels start at 1. The same address formula covers every level. -/
def layout (R : Nat) : (d : Nat) → Nat → HeapLayout d
  | 0,p => .leaf (R+(p-1))
  | d+1,p => .fork (R+(p-1)) (layout R d (2*p)) (layout R d (2*p+1))

theorem root (R d p : Nat) : (layout R d p).root=R+(p-1) := by cases d <;> rfl

theorem label (R d p i : Nat) (hp : 0<p) (mem : i∈(layout R d p).cells) :
    ∃ (t k : Nat), t≤d ∧ p*2^t≤k ∧ k<(p+1)*2^t ∧ 0<k ∧ i=R+(k-1) := by
  induction d generalizing p with
  | zero =>
    have eq : i=R+(p-1) := by simpa [layout,HeapLayout.cells] using mem
    exact ⟨0,p,by omega,by simp,by simp,hp,eq⟩
  | succ d ih =>
    simp only [layout,HeapLayout.cells,List.mem_cons,List.mem_append] at mem
    rcases mem with h | h | h
    · exact ⟨0,p,by omega,by simp,by simp,hp,h⟩
    · obtain ⟨t,k,ht,lo,hi,nz,hk⟩ := ih (2*p) (by omega) h
      have dbl : p*2^(t+1)=(2*p)*2^t := by rw [Nat.pow_succ];ac_rfl
      have enough : (2*p+1)*2^t≤(p+1)*2^(t+1) := by
        rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨t+1,k,by omega,dbl ▸ lo,Nat.lt_of_lt_of_le hi enough,nz,hk⟩
    · obtain ⟨t,k,ht,lo,hi,nz,hk⟩ := ih (2*p+1) (by omega) h
      have lo' : p*2^(t+1)≤(2*p+1)*2^t := by
        rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have hi' : (2*p+1+1)*2^t=(p+1)*2^(t+1) := by
        rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,←Nat.mul_assoc]
        congr 1
        omega
      exact ⟨t+1,k,by omega,Nat.le_trans lo' lo,hi' ▸ hi,nz,hk⟩

theorem bands {p t k q : Nat} (lo : 2^q≤p) (hi : p<2^(q+1))
    (left : p*2^t≤k) (right : k<(p+1)*2^t) :
    2^(q+t)≤k ∧ k<2^(q+t+1) := by
  constructor
  · rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) left
  · rw [show q+t+1=q+1+t by omega,Nat.pow_add]
    exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_right _ (by omega))

theorem sameLevel {k j j' : Nat} (a : 2^j≤k ∧ k<2^(j+1))
    (b : 2^j'≤k ∧ k<2^(j'+1)) : j=j' := by
  rcases Nat.lt_trichotomy j j' with h|h|h
  · have inc := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤j' by omega)
    omega
  · exact h
  · have inc := Nat.pow_le_pow_right (by decide : 0<2) (show j'+1≤j by omega)
    omega

theorem layout_valid (R d p q : Nat) (lo : 2^q≤p) (hi : p<2^(q+1)) :
    (layout R d p).Valid := by
  have pos : 0<p := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  induction d generalizing p q with
  | zero => trivial
  | succ d ih =>
    have loL : 2^(q+1)≤2*p := by simp [Nat.pow_succ];omega
    have hiR : 2*p+1<2^(q+1+1) := by simp only [Nat.pow_succ];omega
    have loR : 2^(q+1)≤2*p+1 := by omega
    have hiL : 2*p<2^(q+1+1) := by omega
    refine ⟨ih _ _ loL hiL (by omega),ih _ _ loR hiR (by omega),?_,?_,?_⟩
    · intro h
      obtain ⟨t,k,_,l,_,nz,eq⟩ := label R d (2*p) _ (by omega) h
      have m := Nat.le_mul_of_pos_right (2*p) (Nat.pow_pos (by decide) : 0<2^t)
      omega
    · intro h
      obtain ⟨t,k,_,l,_,nz,eq⟩ := label R d (2*p+1) _ (by omega) h
      have m := Nat.le_mul_of_pos_right (2*p+1) (Nat.pow_pos (by decide) : 0<2^t)
      omega
    · intro i a b
      obtain ⟨t,k,_,l,u,kz,eq⟩ := label R d (2*p) i (by omega) a
      obtain ⟨s,m,_,l',u',mz,eq'⟩ := label R d (2*p+1) i (by omega) b
      have one : k=m := by omega
      subst m
      have same := sameLevel (bands loL hiL l u) (bands loR hiR l' u')
      have e : s=t := by omega
      subst s
      omega


open PortDeadlineWalk (Job words Chain)

def addr (D p : Nat) := if p=0 then 0 else D+4*(p-1)

def head (D p : Nat) : Route d → Nat
  | .here => addr D (p/2)
  | .left q => head D (2*p) q
  | .right q => head D (2*p+1) q

def spine (D R p : Nat) : Route d → List Job
  | .here => []
  | .left q => spine D R (2*p) q ++ [PortDeadlineTable.job D R (p-1)]
  | .right q => spine D R (2*p+1) q ++ [PortDeadlineTable.job D R (p-1)]

theorem fields (D R p : Nat) (hp : 0<p) :
    PortDeadlineTable.job D R (p-1) =
      ⟨R+(p-1),R+(2*p-1),R+(2*p),addr D (p/2)⟩ := by
  unfold PortDeadlineTable.job addr
  by_cases p0 : p=1
  · subst p; rfl
  have h : p-1≠0 := by omega
  have h' : p/2≠0 := by omega
  rw [ite_eq_right h,ite_eq_right h']
  congr 1 <;> omega

theorem spine_model (D R p : Nat) (hp : 0<p) (q : Route d) :
    (spine D R p q).map PortDeadlineModel.Job.model=(layout R d p).jobs q := by
  induction q generalizing p with
  | here => rfl
  | left q ih =>
    simp only [spine,layout,HeapLayout.jobs,List.map_append,List.map_cons,List.map_nil]
    rw [ih _ (by omega),fields _ _ _ hp,root,root]
    have e : R+2*p=R+(2*p+1-1) := by omega
    rw [e]
    rfl
  | right q ih =>
    simp only [spine,layout,HeapLayout.jobs,List.map_append,List.map_cons,List.map_nil]
    rw [ih _ (by omega),fields _ _ _ hp,root,root]
    have e : R+2*p=R+(2*p+1-1) := by omega
    rw [e]
    rfl

variable {F P : Type}

theorem chain (x : ParityCode.Ctrl F P) (D R H : Nat) (hR : 100≤R)
    (hD : R+(2^H-1)≤D) (cover : ∀ j<2^H-1, words x (D+4*j)=PortDeadlineTable.job D R j)
    (q p : Nat) (hpos : 0<p) (band : p<2^(q+1)) (height : q+d≤H) (w : Route d)
    (tail : List Job) (linked : Chain x D (addr D (p/2)) tail) :
    Chain x D (head D p w) (spine D R p w++tail) := by
  induction w generalizing p q tail with
  | here => exact linked
  | @left d w ih =>
    have pow : 2^(q+1)≤2^H := Nat.pow_le_pow_right (by decide) (by omega)
    have room : p-1<2^H-1 := by omega
    let job := PortDeadlineTable.job D R (p-1)
    have ptr : addr D p=D+4*(p-1) := by simp [addr,show p≠0 by omega]
    have extend : Chain x D (addr D p) (job::tail) := by
      have exactJ := fields D R p hpos
      have later : Chain x D job.next tail := by change Chain x D (PortDeadlineTable.job D R (p-1)).next tail;rw [exactJ]; exact linked
      have fw : words x (addr D p)=job := by rw [ptr];exact cover _ room
      refine ⟨by rw [ptr];omega,fw,?_,?_,?_,?_,later⟩ <;> dsimp [job] <;> rw [exactJ] <;> simp <;> omega
    have child : 2*p<2^(q+1+1) := by rw [Nat.pow_succ];omega
    have z := ih (q+1) (2*p) (by omega) child (by omega) (job::tail) (by rwa [show 2*p/2=p by omega])
    simpa [head,spine,List.append_assoc,job] using z
  | @right d w ih =>
    have pow : 2^(q+1)≤2^H := Nat.pow_le_pow_right (by decide) (by omega)
    have room : p-1<2^H-1 := by omega
    let job := PortDeadlineTable.job D R (p-1)
    have ptr : addr D p=D+4*(p-1) := by simp [addr,show p≠0 by omega]
    have extend : Chain x D (addr D p) (job::tail) := by
      have exactJ := fields D R p hpos
      have later : Chain x D job.next tail := by change Chain x D (PortDeadlineTable.job D R (p-1)).next tail;rw [exactJ]; exact linked
      have fw : words x (addr D p)=job := by rw [ptr];exact cover _ room
      refine ⟨by rw [ptr];omega,fw,?_,?_,?_,?_,later⟩ <;> dsimp [job] <;> rw [exactJ] <;> simp <;> omega
    have child : 2*p+1<2^(q+1+1) := by rw [Nat.pow_succ];omega
    have z := ih (q+1) (2*p+1) (by omega) child (by omega) (job::tail)
      (by rwa [show (2*p+1)/2=p by omega])
    simpa [head,spine,List.append_assoc,job] using z

theorem resident {x : ParityCode.Ctrl F P} {D R d : Nat} (hR : 100≤R)
    (hD : R+(2^d-1)≤D) (cover : ∀ j<2^d-1, words x (D+4*j)=PortDeadlineTable.job D R j)
    (w : Route d) :
    Chain x D (head D 1 w) (spine D R 1 w) ∧
      (spine D R 1 w).map PortDeadlineModel.Job.model=(layout R d 1).jobs w := by
  have e : Chain x D (addr D (1/2)) [] := rfl
  simpa using And.intro (chain x D R d hR hD cover 0 1 (by decide) (by decide) (by omega) w [] e)
    (spine_model D R 1 (by decide) w)


def leafLabel (p : Nat) : Route d → Nat
  | .here => p
  | .left q => leafLabel (2*p) q
  | .right q => leafLabel (2*p+1) q

theorem head_label (D p : Nat) (q : Route d) : head D p q=addr D (leafLabel p q / 2) := by
  induction q generalizing p <;> simp [head,leafLabel, *]

theorem slot_label (R p : Nat) (q : Route d) :
    (layout R d p).slot q=R+(leafLabel p q-1) := by
  induction q generalizing p <;> simp [layout,HeapLayout.slot,leafLabel, *]

theorem leaf_layer (p : Nat) (q : Route d) :
    p*2^d≤leafLabel p q ∧ leafLabel p q<(p+1)*2^d := by
  induction q generalizing p with
  | here => simp [leafLabel]
  | @left d q ih =>
    obtain ⟨lo,hi⟩ := ih (2*p)
    have a : p*2^(d+1)=2*p*2^d := by rw [Nat.pow_succ];ac_rfl
    have b : (2*p+1)*2^d≤(p+1)*2^(d+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨a ▸ lo,Nat.lt_of_lt_of_le hi b⟩
  | @right d q ih =>
    obtain ⟨lo,hi⟩ := ih (2*p+1)
    have a : p*2^(d+1)≤(2*p+1)*2^d := by
      rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have b : (2*p+1+1)*2^d=(p+1)*2^(d+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,←Nat.mul_assoc]
      congr 1 <;> omega
    exact ⟨Nat.le_trans a lo,b ▸ hi⟩

theorem layout_bounds {R D d : Nat} (lo : 100≤R) (hi : R+(2^(d+1)-1)≤D)
    (i : Nat) (m : i∈(layout R d 1).cells) : 100≤i ∧ i<D := by
  obtain ⟨t,k,lt,lower,upper,nz,e⟩ := label R d 1 i (by decide) m
  have target : 2*2^t≤2^(d+1) := by
    rw [←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change k<2*2^t at upper
  omega

open PortChart ParityCode
variable [Field F] [DecidableEq F] [Lean.Grind.IntModule P] [LE P] [DecidableLE P]

theorem boot {D R d : Nat} (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (ready : PortDeadlineTable.Ready x D R (2^d-1)) (Rlo : 100≤R)
    (separate : R+(2^(d+1+1)-1)≤D) :
    ∃ y, Runs sc u PortDeadlineTable.program x y (40*(2^d-1)+19) ∧
      (∀ q : Route (d+1),
        Chain y D (head D 1 q) (spine D R 1 q) ∧
        (spine D R 1 q).map PortDeadlineModel.Job.model=(layout R (d+1) 1).jobs q) := by
  have Dlo : 100≤D := by omega
  obtain ⟨y,run,table,_,_,_,_⟩ := PortDeadlineTable.run (sc:=sc) (u:=u) ready Dlo
  have eq : 2^(d+1)-1=2*(2^d-1)+1 := by
    rw [Nat.pow_succ]
    have : 0<2^d := Nat.pow_pos (by decide)
    omega
  have wide : R+(2^(d+1)-1)≤D := by rw [Nat.pow_succ] at separate;omega
  exact ⟨y,run,fun q => resident Rlo wide (by rwa [←eq] at table) q⟩

#print axioms boot
#print axioms resident
#print axioms layout_valid
end PortDeadlineHeap
