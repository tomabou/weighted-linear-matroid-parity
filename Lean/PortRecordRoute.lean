import PortRecordHeap

/-! Closed arithmetic indexing of the complete deadline tree. Sorted
axis i owns the i-th leaf. The parent descriptor advances by four
words after every second leaf; no division is executed on the tape. -/
namespace PortRecordRoute
open Lean.Grind PortDeadlineTree PortDeadlineHeap
open PortDeadlineWalk (Job)
open PortDeadlineSort (Sealed)

variable {d : Nat}

def ord : {n : Nat} → Route n → Nat
  | _, .here => 0
  | _, .left w => ord w
  | _, @Route.right t w => 2^t + ord w

def traceAt : (d : Nat) → Nat → Route d
  | 0,_ => .here
  | d+1,i => if i<2^d then .left (traceAt d i) else .right (traceAt d (i-2^d))

theorem small (w : Route d) : ord w < 2^d := by
  induction w with
  | here => decide
  | left _ ih | right _ ih => rw [ord,Nat.pow_succ];omega

theorem trace (w : Route d) : traceAt d (ord w) = w := by
  induction w with
  | here => rfl
  | left w ih => rw [ord,traceAt,ite_eq_left (small w),ih]
  | right w ih =>
    rw [ord,traceAt,ite_eq_right (by omega),Nat.add_sub_cancel_left,ih]

theorem index {i : Nat} (h : i<2^d) : ord (traceAt d i) = i := by
  induction d generalizing i with
  | zero => rw [traceAt,ord];omega
  | succ d ih =>
    rw [traceAt]
    rw [Nat.pow_succ] at h
    split
    · exact ih (by omega)
    rw [ord,ih (by omega)]
    omega

theorem inj {u v : Route d} (eq : ord u=ord v) : u=v :=
  (trace u).symm.trans ((congrArg (traceAt d) eq).trans (trace v))

theorem label (p : Nat) (w : Route d) : leafLabel p w = p*2^d + ord w := by
  induction w generalizing p with
  | here => simp [ord,leafLabel]
  | @left d w ih =>
    rw [leafLabel,ord,ih,Nat.pow_succ]
    congr 1;ac_rfl
  | @right d w ih =>
    rw [leafLabel,ord,ih,Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    congr 1;ac_rfl

def leaf (R d : Nat) := R+(2^(d+1)-1)
def parent (D d : Nat) := D+4*(2^d-1)
def count (d : Nat) := 2^(d+1)
def cells (d : Nat) := 2^(d+1+1)-1
def keysAfter (D d : Nat) := D+4*(2^(d+1)-1)

theorem slot (R : Nat) (w : Route (d+1)) :
    (layout R (d+1) 1).slot w=leaf R d+ord w := by
  rw [slot_label,label,Nat.one_mul,leaf]
  have h : 0<2^(d+1) := Nat.pow_pos (by decide)
  omega

theorem first (D : Nat) (w : Route (d+1)) :
    head D 1 w=PortRecordStride.last (parent D d) (ord w) := by
  rw [head_label,label,Nat.one_mul,PortDeadlineHeap.addr,Nat.pow_succ,
    PortRecordStride.last,parent]
  have h : 0<2^d := Nat.pow_pos (by decide)
  rw [ite_eq_right (by omega)]
  omega

theorem sealedAux (D R H stop : Nat) (sep : D+4*(2^H-1)≤stop)
    (q p : Nat) (hpos : 0<p) (band : p<2^(q+1)) (height : q+d≤H) (w : Route d)
    (tail : List Job) (linked : Sealed D stop (addr D (p/2)) tail) :
    Sealed D stop (head D p w) (spine D R p w++tail) := by
  induction w generalizing p q tail with
  | here => exact linked
  | @left d w ih =>
    have pow : 2^(q+1)≤2^H := Nat.pow_le_pow_right (by decide) (by omega)
    let job := PortDeadlineTable.job D R (p-1)
    have ext : Sealed D stop (addr D p) (job::tail) := by
      rw [Sealed,addr,ite_eq_right (by omega)]
      exact ⟨by omega,by omega,by unfold job;rw [fields D R p hpos];exact linked⟩
    have child : 2*p<2^(q+1+1) := by rw [Nat.pow_succ];omega
    have z := ih (q+1) (2*p) (by omega) child (by omega) (job::tail) (by rwa [show 2*p/2=p by omega])
    simpa [head,spine,List.append_assoc,job] using! z
  | @right d w ih =>
    have pow : 2^(q+1)≤2^H := Nat.pow_le_pow_right (by decide) (by omega)
    let job := PortDeadlineTable.job D R (p-1)
    have ext : Sealed D stop (addr D p) (job::tail) := by
      rw [Sealed,addr,ite_eq_right (by omega)]
      exact ⟨by omega,by omega,by unfold job;rw [fields D R p hpos];exact linked⟩
    have child : 2*p+1<2^(q+1+1) := by rw [Nat.pow_succ];omega
    have z := ih (q+1) (2*p+1) (by omega) child (by omega) (job::tail)
      (by rwa [show (2*p+1)/2=p by omega])
    simpa [head,spine,List.append_assoc,job] using! z

theorem sealed (D R stop : Nat) (sep : keysAfter D d≤stop) (w : Route (d+1)) :
    Sealed D stop (head D 1 w) (spine D R 1 w) := by
  simpa using! sealedAux D R (d+1) stop sep 0 1 (by decide) (by decide) (by omega) w [] trivial

#print axioms small
#print axioms trace
#print axioms index
#print axioms inj
#print axioms label
#print axioms slot
#print axioms first
#print axioms sealedAux
#print axioms sealed

end PortRecordRoute
