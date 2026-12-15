import WordAuditExpose
import WordAuditPaper
import WordAuditPadded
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

variable {N:Nat}

variable {F:Type} [Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

/-- The record is independent of event data. Registers 14,15,16 are free
event inputs after construction. Register 23 permanently shadows the
first agenda cursor. -/
structure Template (σ:State b w) (a T P Q D N:Nat) : Prop where
  shape:Select.Shape σ a P Q T (index σ 14) (index σ 15) D N
  openAt:26<index σ 8
  stay:index σ 21=index σ 8
  tail:index σ 22=index σ 8+N
  original:index σ 23=a
  left:26<P
  right:26<Q
  root:26<T
  start:26<a

structure Space (b f a T P Q D N:Nat) : Prop where
  low:26<a
  left:f<P
  right:f<Q
  separation:P+N≤Q ∨ Q+N≤P
  endpoints:Small b (P+N) ∧ Small b (Q+N)
  room:a+(5*N-5)≤T
  storage:T+3*D+6*N≤f
  exactN:N=2^D

theorem shape (space:Space b f a T P Q D N)
    (memory:Laid s a T P Q D N) (state:∀i,Small b i→index σ i=s i) :
    Template σ a T P Q D N:=by
  obtain ⟨low,lp,lq,sep,⟨cap,cap'⟩,room,storage,eq⟩:=space
  have pos:0<N:=eq.symm ▸ Nat.two_pow_pos D
  have q:(agenda D P Q N).length=5*N-5:=by
    have:=Agenda.agenda_size D P Q N;omega
  have r:(tree D Q N T).length=6*N-3:=by
    have:=Bisect.count D Q N T pos (Nat.le_of_eq eq);omega
  have top:Small b (a+(agenda D P Q N).length):=cap.down (by omega)
  have endpt:Small b (T+(tree D Q N T).length):=cap.down (by omega)
  have reg (i:Nat) (le:i≤26):index σ i=s i:=state _ (cap.down (by omega))
  have seedAt:index σ 8=seed D P Q:=(reg 8 (by decide)).trans memory.active
  have input:=Select.either D P Q
  refine ⟨⟨⟨by omega,top,(reg 11 (by decide)).trans memory.head,?_⟩,
    by rw [reg 12 (by decide),memory.limit,q],
    ⟨by omega,by omega,cap,cap',sep⟩,⟨by omega,endpt,?_⟩,by omega,⟨by omega,by omega⟩,
    (reg 2 (by decide)).trans memory.zero,(reg 13 (by decide)).trans memory.record,
    rfl,rfl,seedAt,by omega,by omega⟩,by omega,?_,?_,(reg 23 (by decide)).trans memory.frozen,by omega,by omega,by omega,by omega⟩
  · intro d j hit
    have lt:d<(agenda D P Q N).length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact (state _ (top.down (by omega))).trans (memory.slots d j hit)
  · intro d j hit
    have lt:d<(tree D Q N T).length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact (state _ (endpt.down (by omega))).trans (memory.links d j hit)
  · rw [reg 21 (by decide),reg 8 (by decide),memory.copy]
  rw [reg 22 (by decide),reg 8 (by decide),memory.upper]

theorem construct (space:Space b f a T P Q D N)
    (loaded:Begin (index σ) f a T P Q D)
    (L:Lines b pc (emit program pc) prog) (start:σ.pc.val=pc)
    (size:Capped (index σ) slots) (sm:Small b (slots+cost N D)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤cost N D ∧
      τ.pc.val=pc+width program ∧ Template τ a T P Q D N ∧
      (∀i,Small b i→26<i→(i<a∨f≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  obtain ⟨s,body,done,keep⟩:=first loaded space.low space.left space.right space.room
    space.storage space.exactN
  have ok:Small b (peak program):=space.endpoints.1.down (by
    have:=space.low; have:=space.room; have:=space.storage; have:=space.left;have:=narrow;omega)
  obtain ⟨τ,fee,run,bound,finish,state,eq,out⟩:=realize (C:=C) (I:=I) (H:=H) body L ok start size sm
  exact ⟨τ,fee,run,bound,finish,shape space done state,
    fun i si lo off=>(state i si).trans (keep i lo off),eq,out⟩

theorem charge_bound (pos:0<n) (le:N≤48*n) (size:D≤N) :
    cost N D≤700000*(n*n):=by
  have sq:=Nat.mul_le_mul le le
  rw [Nat.mul_assoc 48 n,Nat.mul_left_comm n 48] at sq
  have ln:n≤n*n:=by simpa using Nat.mul_le_mul_left n pos
  unfold cost
  omega

#print axioms construct
#print axioms charge_bound
end WordAudit.Foreign.Weave
