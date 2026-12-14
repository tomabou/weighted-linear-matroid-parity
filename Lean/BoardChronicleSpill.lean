import PortScrubSeed
import PortChartReleaseMachine

/-! A finite unrolled register checkpoint around the Schur pivot. The
pointer is recomputed on both sides; no low register is assumed to
survive the pivot. -/
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortScanArena (Arena)
open PortFreshBank (Space)
open TensorBlocks (Table)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u:Input F P} {x y z:Ctrl F P} {t:Table} {N R p:Nat} {ks:List Nat}
    {s:FiveStore.Store F}

def stack : List Nat → Cmd
  | [] => block []
  | k::ks => block [.save 10 k,.inc 10] ;;ₚ stack ks

def recall : List Nat → Cmd
  | [] => block []
  | k::ks => block [.get k 10,.inc 10] ;;ₚ recall ks

def Fits (ks:List Nat) := ∀k∈ks,22≤k ∧ k≤42
def Saved (o y:Ctrl F P) (p:Nat) (ks:List Nat) :=
  ∀j:Nat,∀ m:j<ks.length,y.index (p+j)=o.index (ks[j])

structure Spill (x y:Ctrl F P) (p:Nat) (ks:List Nat) : Prop where
  stored : Saved x y p ks
  same : ∀i,i≠10→i<p ∨ p+ks.length≤i→y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

structure Reload (o x y:Ctrl F P) (ks:List Nat) : Prop where
  data : ∀k∈ks,y.index k=o.index k
  same : ∀i,i≠10→i∉ks→y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem stackRun (sc:Scalars P) (u:Input F P) (small:Fits ks) (hi:42<p)
    (ptr:x.index 10=p) :
    ∃y,Runs sc u (stack ks) x y (2*ks.length) ∧ Spill x y p ks := by
  induction ks generalizing p x with
  | nil => exact ⟨x,straight sc u x [],fun j m=>False.elim (by simp at m),fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | cons k ks ih =>
    let w:=setI (setI x p (x.index k)) 10 (p+1)
    have wr:Runs sc u (block [.save 10 k,.inc 10]) x w 2:=by
      have step:after sc x [.save 10 k,.inc 10]=w:=by
        simp [after,act,setI,put,w,ptr,show 10≠p by omega]
      rw [←step];exact straight sc u x _
    have tail:Fits ks:=fun j mj=>small _ (List.mem_cons_of_mem _ mj)
    obtain ⟨y,r,b⟩:=ih tail (p:=p+1) (x:=w) (by omega) (set_eq _ _ _)
    refine ⟨y,(wr.seq r).mono (by simp [Nat.mul_add,Nat.add_comm]),?_,?_,b.field,b.value,b.result⟩
    · intro j m
      cases j with
      | zero =>
        rw [Nat.add_zero,b.same _ (by omega) (.inl (by omega))]
        exact (set_ne _ _ (by omega : p≠10)).trans (set_eq _ _ _)
      | succ j =>
        have a:j<ks.length:=by simpa using m
        have l:=tail _ (List.getElem_mem a)
        rw [show p+j.succ=p+1+j by omega,b.stored _ a]
        unfold w
        rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
        rfl
    intro i li off
    rw [List.length_cons] at off
    rw [b.same _ li (by omega)]
    unfold w
    rw [set_ne _ _ li,set_ne _ _ (by omega)]

theorem recallRun (sc:Scalars P) (u:Input F P) (small:Fits ks) (hi:42<p)
    (ptr:x.index 10=p) (h:Saved z x p ks) :
    ∃y,Runs sc u (recall ks) x y (2*ks.length) ∧ Reload z x y ks := by
  induction ks generalizing p x with
  | nil => exact ⟨x,straight sc u x [],fun _ m=>False.elim (List.not_mem_nil m),fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | cons k ks ih =>
    have hk:=small k List.mem_cons_self
    have first:x.index p=z.index k:=h 0 (by simp)
    let w:=setI (setI x k (z.index k)) 10 (p+1)
    have wr:Runs sc u (block [.get k 10,.inc 10]) x w 2:=by
      have step:after sc x [.get k 10,.inc 10]=w:=by
        simp [after,act,setI,put,w,ptr,first,show 10≠k by omega]
      rw [←step];exact straight sc u x _
    have tail:Fits ks:=fun j mj=>small _ (List.mem_cons_of_mem _ mj)
    have next:Saved z w (p+1) ks:=by
      intro j mj
      unfold w
      rw [set_ne _ _ (by omega),set_ne _ _ (by omega),show p+1+j=p+j.succ by omega,
        h j.succ (by simpa using mj)]
      rfl
    obtain ⟨y,r,b⟩:=ih tail (x:=w) (p:=p+1) (by omega) (set_eq _ _ _) next
    refine ⟨y,(wr.seq r).mono (by simp [Nat.mul_add,Nat.add_comm]),?_,?_,b.field,b.value,b.result⟩
    · intro i mi
      by_cases old:i∈ks
      · exact b.data _ old
      have eq: i=k:=(List.mem_cons.mp mi).resolve_right old
      subst i
      rw [b.same _ (by omega) old]
      unfold w
      rw [set_ne _ _ (by omega),set_eq]
    intro i li off
    simp only [List.mem_cons,_root_.not_or] at off
    rw [b.same _ li off.2]
    unfold w
    rw [set_ne _ _ li,set_ne _ _ off.1]

#print axioms stackRun
#print axioms recallRun
end PortEpoch.Physical.Door
