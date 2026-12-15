import WordAuditSpin
import WordAuditRise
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

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

def enlarge := climb ⋈ₛ rise ⋈ₛ adjust

structure Display (s:Slots) (d n f a t p q Q D:Nat) : Prop where
  zero:s 2=0
  cut:s 3=f
  qty:s 4=n
  size:s 5=6*n-3
  jobs:s 10=a
  finish:s 11=a+(5*n-5)
  entry:s 12=t
  last:s 13=t+(6*n-3)
  left:s 14=p
  right:s 15=q
  fixed:s 16=Q
  level:s 17=d
  stop:s 18=D
  work:Holds s a (agenda d p q n)
  links:Holds s t (tree d Q n t)
  dyadic:n=2^d

def KeepSlab (a f:Nat) (s t:Slots) := ∀i,26<i→(i<a∨f≤i)→t i=s i

theorem KeepSlab.trans (h:KeepSlab a f s t') (t:KeepSlab a f t' u') : KeepSlab a f s u':=
  fun i l u=>(t i l u).trans (h i l u)

theorem price_enlarge (n:Nat) (pos:0<n) :
    twinBill n (6*n-3) (6*n-3)+4*n+11+
      (twinBill n (6*n-3) (5*n-5)+8*n+17+(4*(n+(6*n-3))+13)) ≤ 600*(n*n) := by
  have sq:n≤n*n:=by simpa using Nat.mul_le_mul_left n pos
  have a:=Nat.mul_le_mul
    (show 4*(n+(6*n-3))+12≤40*n by omega)
    (show 6*n-3≤6*n by omega)
  have b:=Nat.mul_le_mul
    (show 4*(n+(6*n-3))+12≤40*n by omega)
    (show 5*n-5≤5*n by omega)
  rw [Nat.mul_assoc 40,Nat.mul_left_comm n 6] at a
  rw [Nat.mul_assoc 40,Nat.mul_left_comm n 5] at b
  unfold twinBill
  omega

theorem expand (cur:Display s d n f a t p q Q D)
    (lo:26<a) (lp:f<p) (lq:f<q) (fixed:f<Q)
    (room:a+(5*(2*n)-5)≤t-3) (endpt:t-3+(6*(2*n)-3)≤f) :
    ∃y,Paint enlarge s y (600*(n*n)) ∧ Display y (d+1) (2*n) f a (t-3) q p Q D ∧
      KeepSlab a f s y := by
  have pos:0<n:=cur.dyadic.symm ▸ Nat.two_pow_pos d
  have len:(agenda d p q n).length=5*n-5:=by
    have :=Agenda.agenda_size d p q n
    have :=cur.dyadic
    omega
  obtain ⟨x,one,top,tail,tr,kx⟩:=
    climb_once s cur.zero cur.cut cur.qty cur.size cur.fixed cur.entry cur.last cur.links
      (by omega) fixed (by omega) cur.dyadic
  have kept (i:Nat) (ok:stable i) (skip:i≠12) (skip':i≠13) (small:i≤26) : x i=s i :=
    kx i ok skip skip' (by omega)
  have work:Holds x a (agenda d p q n):=
    cur.work.keep (fun i low high=>kx i (by unfold stable;omega) (by omega) (by omega) (by omega))
  obtain ⟨y,two,jobs,jobsOK,ky⟩:=rise_once x
    ((kept 2 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.zero)
    ((kept 3 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.cut)
    ((kept 4 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.qty)
    ((kept 5 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.size)
    ((kept 14 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.left)
    ((kept 15 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.right)
    ((kept 10 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.jobs)
    ((kept 11 (by unfold stable;decide) (by decide) (by decide) (by decide)).trans cur.finish)
    work lo lp lq cur.dyadic
  have kp (i:Nat) (ok:stable i) (skip:i≠11) (small:i≤26) : y i=x i :=
    ky i ok skip (by omega)
  have regs (i:Nat) (ok:stable i) (skip:i<11 ∨ 13<i) (small:i≤26) : y i=s i :=
    (kp i ok (by omega) small).trans (kept i ok (by omega) (by omega) small)
  have moved:Holds y (t-3) (tree (d+1) Q (2*n) (t-3)):=
    tr.keep (fun i low _=>ky i (by unfold stable;omega) (by omega) (by omega))
  obtain ⟨z,three,next,span,left,right,tick,kz⟩:=advance y
  have safe (i:Nat) (ok:26<i) : z i=y i:=kz _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [regs 4 (by unfold stable;decide) (by decide) (by decide),cur.qty,
      regs 5 (by unfold stable;decide) (by decide) (by decide),cur.size] at three
  rw [regs 4 (by unfold stable;decide) (by decide) (by decide),cur.qty] at next
  rw [regs 5 (by unfold stable;decide) (by decide) (by decide),cur.size] at span
  refine ⟨z,(one.join (two.join three)).le (price_enlarge n pos),
    ⟨?_,?_,next,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      jobsOK.keep (fun i low _=>safe i (by omega)),moved.keep (fun i low _=>safe i (by omega)),
      by rw [Nat.pow_succ,←cur.dyadic,Nat.mul_comm]⟩,?_⟩
  · rw [kz 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 2 (by unfold stable;decide) (by decide) (by decide),cur.zero]
  · rw [kz 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 3 (by unfold stable;decide) (by decide) (by decide),cur.cut]
  · rw [kz 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 10 (by unfold stable;decide) (by decide) (by decide),cur.jobs]
  · rw [kz 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),jobs]
  · rw [kz 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      kp 12 (by unfold stable;decide) (by decide) (by decide),top]
  · rw [kz 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      kp 13 (by unfold stable;decide) (by decide) (by decide),tail]
  · rw [left,regs 15 (by unfold stable;decide) (by decide) (by decide),cur.right]
  · rw [right,regs 14 (by unfold stable;decide) (by decide) (by decide),cur.left]
  · rw [kz 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 16 (by unfold stable;decide) (by decide) (by decide),cur.fixed]
  · rw [tick,regs 17 (by unfold stable;decide) (by decide) (by decide),cur.level]
  · rw [kz 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 18 (by unfold stable;decide) (by decide) (by decide),cur.stop]
  intro i low off
  have good:stable i:=by unfold stable;omega
  rw [safe _ low,ky _ good (by omega) (by omega),kx _ good (by omega) (by omega) (by omega)]

#print axioms expand
end WordAudit.Foreign.Weave
