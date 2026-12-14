import BoardChronicleSpill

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

open PortScrub (atRun atStep)
open PortScanArena (limit mark Protected)
open PortClip (Live)
open PortFreshBank (top)
def keepers:List Nat:=[22,23,24,30,31,32,33,34,35,42]
def locker (R N:Nat):=R+298*N+4

theorem fits : Fits keepers := by
  intro k m
  simp [keepers] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem room {n:Nat} (pos:0<n) : locker R (physical n)+keepers.length≤limit n R := by
  have loc:=PortScanArena.location n R
  have large:64≤physical n:=by unfold physical;omega
  change R+298*physical n+4+10≤limit n R
  unfold mark at loc
  omega

def tick4 := block [.inc 10,.inc 10,.inc 10,.inc 10]
def seek (t:Table) := (PortRole.recover t ;;ₚ atStep 10 36 298) ;;ₚ tick4
def portage (n:Nat) := 421*physical n+64

structure Located (x y:Ctrl F P) (R N:Nat) : Prop where
  ptr : y.index 10=locker R N
  same : ∀i,i<10 ∨ 21<i ∧ i≠36 → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem locate (sc:Scalars P) (sp:Space t u x) (ar:Arena t u R x)
    (dim:x.index 1=physical u.n) :
    ∃y,Runs sc u (seek t) x y (portage u.n) ∧ Located x y R (physical u.n) := by
  obtain ⟨v,p,f,base,k⟩:=PortRole.recoverRun sc sp
  obtain ⟨w,q,b⟩:=atRun sc u v 10 36 298 (by decide) (by decide)
  have size: v.index 1=physical u.n:=(f.same _ (by decide)).trans dim
  rw [size] at q
  have addr:w.index 10=R+298*physical u.n:=by
    rw [b.sum,base,ar.first,size,Nat.mul_comm]
  let z:=setI (setI (setI (setI w 10 (w.index 10+1)) 10 (w.index 10+2)) 10 (w.index 10+3)) 10 (w.index 10+4)
  have inc:Runs sc u tick4 w z 4:=by
    have step:after sc w [.inc 10,.inc 10,.inc 10,.inc 10]=z:=by
      simp [after,act,setI,put,z]
    rw [←step];exact straight sc u w _
  refine ⟨z,((p.seq q).seq inc).mono (by unfold portage PortScanMeta.fee;omega),?_,?_,
    b.field.trans f.field,b.val.trans f.val,b.res.trans f.res⟩
  · unfold z locker
    rw [set_eq,addr]
  intro i m
  unfold z
  repeat rw [set_ne _ _ (by omega)]
  rw [b.fix _ (by omega) (by omega)]
  exact m.elim (fun l=>f.same _ (.inl l)) (fun r=>k _ r.1 r.2)

def putAside (t:Table) := seek t ;;ₚ stack keepers
def pickUp (t:Table) := seek t ;;ₚ recall keepers
def perSide (n:Nat) := portage n+20

structure Parked (x y:Ctrl F P) (R N:Nat) : Prop where
  stash : Saved x y (locker R N) keepers
  same : ∀i,i<10 ∨ 21<i ∧ i≠36 → i<locker R N ∨ locker R N+10≤i → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem putAsideRun (sc:Scalars P) (sp:Space t u x) (ar:Arena t u R x)
    (dim:x.index 1=physical u.n) :
    ∃y,Runs sc u (putAside t) x y (perSide u.n) ∧ Parked x y R (physical u.n) := by
  obtain ⟨w,r,b⟩:=locate sc sp ar dim
  have high:=PortFreshBank.before t u
  have large:42<locker R (physical u.n):=by
    have :=ar.above
    unfold top locker at *
    omega
  obtain ⟨y,h,z⟩:=stackRun sc u fits large b.ptr
  refine ⟨_,r.seq h,?_,?_,z.field.trans b.field,z.value.trans b.value,z.result.trans b.result⟩
  · intro j m
    rw [z.stored _ m]
    have l:=List.getElem_mem m
    have ne:36∉keepers:=by decide
    exact b.same _ (.inr ⟨(fits _ l).1,fun eq=>ne (eq ▸ l)⟩)
  intro i m p
  exact (z.same _ (by omega) p).trans (b.same _ m)

variable {o:Ctrl F P}
theorem pickUpRun (sc:Scalars P) (sp:Space t u x) (ar:Arena t u R x)
    (dim:x.index 1=physical u.n) (saved:Saved o x (locker R (physical u.n)) keepers) :
    ∃y,Runs sc u (pickUp t) x y (perSide u.n) ∧ Untouched x y 10 42 ∧
      ∀i∈keepers,y.index i=o.index i := by
  obtain ⟨w,r,b⟩:=locate sc sp ar dim
  have high:=PortFreshBank.before t u
  have large:42<locker R (physical u.n):=by
    have :=ar.above
    unfold top locker at *
    omega
  have now:Saved o w (locker R (physical u.n)) keepers:=by
    intro j m
    rw [b.same _ (by omega)]
    exact saved _ m
  obtain ⟨y,h,z⟩:=recallRun sc u fits large b.ptr now
  refine ⟨_,r.seq h,⟨?_,z.field.trans b.field,z.value.trans b.value,z.result.trans b.result⟩,z.data⟩
  intro i m
  exact (z.same _ (by omega) (fun h=>by have:=fits _ h;omega)).trans (b.same _ (by omega))

#print axioms locate
#print axioms putAsideRun
#print axioms pickUpRun
end PortEpoch.Physical.Door
