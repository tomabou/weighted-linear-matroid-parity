import WordAuditResident
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

/-- The two tapes use a common transliteration stroke. Pointers to cells
in the dyadic key arrays are raised by the old width, non-null branch
pointers by the old tree size. The dividing fence lies between them. -/
def shift (f h n v:Nat) : Nat := if v=0 then 0 else if v≤f then v+h else v+n

theorem data (lo:f<p) : shift f h n p=p+n := by
  simp [shift,show p≠0 by omega,show ¬p≤f by omega]

theorem link (lo:0<p) (hi:p≤f) : shift f h n p=p+h := by
  simp [shift,show p≠0 by omega,hi]

theorem jobs (lp:f<p) (lq:f<q) (d h n a:Nat) :
    (agenda d p q a).map (shift f h n)=agenda d (p+n) (q+n) a := by
  induction d generalizing p q a with
  | zero=>rfl
  | succ d ih=>
    simp only [agenda,List.map_append,job,List.map_cons,List.map_nil]
    rw [ih lq lp,ih (by omega) (by omega),data lp,data lq,data (by omega),data (by omega)]
    rw [Nat.add_right_comm q (a/2) n,Nat.add_right_comm p (a/2) n,Nat.add_right_comm p a n]

theorem links (lq:f<q) (base:0<t) (hi:t+6*a≤f+3)
    (large:0<a) (depth:a≤2^d) :
    (tree d q a t).map (shift f h n)=tree d (q+n) a (t+h) := by
  induction d generalizing q a t with
  | zero=>simp [tree,shift,show q≠0 by omega,show ¬q≤f by omega]
  | succ d ih=>
    by_cases leaf:a≤1
    · simp [tree,leaf,shift,show q≠0 by omega,show ¬q≤f by omega]
    rw [Nat.pow_succ] at depth
    have l:=ih (a:=a/2) (t:=t+3) lq (by omega) (by omega) (by omega) (by omega)
    have r:=ih (a:=a-a/2) (t:=t+6*(a/2)) (q:=q+a/2) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [tree,tree,ite_eq_right leaf,ite_eq_right leaf]
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [l,r,data (by omega),link (by omega) (by omega),link (by omega) (by omega)]
    rw [Nat.add_right_comm q (a/2) n,Nat.add_right_comm t 3 h,
      Nat.add_right_comm t (6*(a/2)) h]

def triple (q t n:Nat) := [q+n,t+6*n-3,t]

theorem double_tree (lq:f<q) (base:3<t) (hi:t+6*n≤f+3)
    (size:n=2^d) :
    tree (d+1) q (2*n) (t-3)=
      triple q t n++tree d q n t++(tree d q n t).map (shift f (6*n-3) n) := by
  have large:0<n:=size.symm ▸ Nat.two_pow_pos d
  rw [links lq (by omega) hi large (Nat.le_of_eq size),tree,ite_eq_right (by omega)]
  simp only [show 2*n/2=n by omega,show 2*n-n=n by omega,show t-3+3=t by omega,
     show t-3+6*n=t+6*n-3 by omega,show t+(6*n-3)=t+6*n-3 by omega]
  rfl

theorem double_agenda (lp:f<p) (lq:f<q) (d h n:Nat) :
    agenda (d+1) q p (2*n)=
      agenda d p q n++(agenda d p q n).map (shift f h n)++job q p n (2*n) := by
  rw [jobs lp lq,agenda,show 2*n/2=n by omega,show 2*n-n=n by omega]

theorem job_small (lp:Small b (p+a)) (lq:Small b (q+a)) (d:Nat) :
    ∀i∈agenda d p q a, Small b i:=by
  induction d generalizing p q a with
  | zero=>simp [agenda]
  | succ d ih=>
    simp only [agenda,List.mem_append,job,List.mem_cons,List.not_mem_nil,or_false]
    intro i hi
    rcases hi with (ha|hb)|(rfl|rfl|rfl|rfl|rfl)
    · exact ih (lq.down (by omega)) (lp.down (by omega)) _ ha
    · exact ih (lq.down (by omega)) (lp.down (by omega)) _ hb
    all_goals first | exact lp | exact lp.down (by omega) | exact lq.down (by omega)

theorem tree_small (lq:Small b (q+a)) (bound:Small b (t+6*a-3))
    (large:0<a) (depth:a≤2^d) :
    ∀i∈tree d q a t, Small b i:=by
  induction d generalizing a q t with
  | zero=>
    intro i hi
    simp [tree] at hi
    exact lq.down (by omega)
  | succ d ih=>
    by_cases leaf:a≤1
    · intro i hi
      simp [tree,leaf] at hi
      exact lq.down (by omega)
    rw [Nat.pow_succ] at depth
    simp only [tree,ite_eq_right leaf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    intro i hi
    rcases hi with ((rfl|rfl|rfl)|left)|right
    · exact lq.down (by omega)
    · exact bound.down (by omega)
    · exact bound.down (by omega)
    · exact ih (lq.down (by omega)) (bound.down (by omega)) (by omega) (by omega) _ left
    · exact ih (lq.down (by omega)) (bound.down (by omega)) (by omega) (by omega) _ right

#print axioms tree_small
#print axioms job_small
#print axioms double_tree
#print axioms double_agenda
end WordAudit.Foreign.Weave
