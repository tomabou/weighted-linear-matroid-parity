import BoardChroniclePorter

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
variable {j d r c K:Nat} {s₁:FiveStore.Store F}
open RollKernel (Recipe)
open FiveStore (eval)
open Schur (Issued Trail)
open StencilPivotCursor (Stable key)
open StencilStartup (directory)
open PortChart (tape)

def inRange (u:Input F P) (R i:Nat) := i<locker R (physical u.n) ∨ locker R (physical u.n)+10≤i

structure Docked (t:Table) (u:Input F P) (R:Nat) (s₁:FiveStore.Store F) (x y:Ctrl F P) : Prop where
  live : Live t u s₁ y
  arena : Arena t u R y
  space : Space t u y
  saved : ∀i∈keepers,y.index i=x.index i
  fixed : ∀i,archive t u.n≤i→i<x.index (header t+1)→inRange u R i→y.index i=x.index i
  field : ∀i,RollRoute.reserve t≤i→i<x.index (header t+1)→y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result
  base : x.index (header t+1)≤y.index (header t+1)

def dockCmd (a:Recipe .rect (2*K) (4*K+1)) :=
  (putAside a.tab ;;ₚ Schur.machine a) ;;ₚ pickUp a.tab

def dockFee (a:Recipe .rect (2*K) (4*K+1)) (n j:Nat) :=
  (perSide n+Schur.charge a n j)+perSide n

theorem moved (v:Live t u s₁ y) (prior:Space t u x)
    (b:x.index (header t+1)≤y.index (header t+1))
    (keep:∀i,archive t u.n≤i→i<top t u→y.index i=x.index i) :
    Space t u y := by
  have h:=PortFreshBank.before t u
  have alt:PortFreshBank.base t u<top t u:=by unfold top;omega
  exact ⟨⟨v.live.dim,(keep _ (by omega) (by omega)).trans prior.pairs,prior.small,
    Nat.le_trans prior.room b⟩,(keep _ (by omega) (by omega)).trans prior.rank,
    Nat.le_trans prior.high b,prior.even,prior.legal⟩

theorem Parked.keep (h:Parked x y R (physical u.n)) (pos:0<u.n) (t:Table) :
    Protected t u R x y := by
  have lo:=PortFreshBank.before t u
  have hi:=room (R:=R) pos
  change locker R (physical u.n)+10≤limit u.n R at hi
  exact ⟨fun i c _ lk=>h.same _ (by omega) (by unfold locker at *;omega),
    fun _ _=>congrFun h.field _,fun _ _ _=>congrFun h.value _,h.result⟩

theorem picked (h:Untouched x y 10 42) (R:Nat) (t:Table) (u:Input F P) :
    Protected t u R x y := by
  have lo:=PortFreshBank.before t u
  exact ⟨fun i c _ _=>h.same _ (by omega),fun _ _=>congrFun h.field _,
    fun _ _ _=>congrFun h.val _,h.res⟩

theorem dockRun (a:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P)
    (buf:Live a.tab u s x) (sp:Space a.tab u x) (ar:Arena a.tab u R x)
    (row:x.index 22=d) (col:x.index 23=r) (donor:x.index 24=c)
    (hd:d<physical u.n) (hr:r<physical u.n) (hc:c<physical u.n)
    (nz:eval s d r≠0) :
    ∃y s₁ j,Runs sc u (dockCmd a) x y (dockFee a u.n j) ∧
       Trail u.n s d r c s₁ j ∧ Docked a.tab u R s₁ x y := by
  have lo:=PortFreshBank.before a.tab u
  have hi:=ar.above
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have head:header a.tab+1<R:=by unfold top at *;omega
  have big:42<locker R (physical u.n):=by unfold locker;omega
  have hs:locker R (physical u.n)+10≤limit u.n R:=room pos
  have low : key (directory a.tab u.n) (physical u.n)+2=archive a.tab u.n:=
    (PortScanArena.below a.tab u).2.2.1
  have bottom : archive a.tab u.n≤R:=by unfold top at hi;omega
  obtain ⟨z,save,f⟩:=putAsideRun sc sp ar buf.live.factors.dim
  have keep:=f.keep pos a.tab
  have frame:=keep.arena ar
  have port:=keep.buffer ar buf
  have ez:z.index (header a.tab+1)=x.index (header a.tab+1):=
    f.same _ (by omega) (.inl (by unfold locker;omega))
  obtain ⟨v,s₁,j,go,trail,issued⟩:=Schur.machineRun a sc port frame
    ((f.same 22 (by decide) (.inl (by omega))).trans row)
    ((f.same 23 (by decide) (.inl (by omega))).trans col)
    ((f.same 24 (by decide) (.inl (by omega))).trans donor) hd hr hc nz
  have grown:z.index (header a.tab+1)≤v.index (header a.tab+1):=issued.frame.base
  have up : x.index (header a.tab+1)≤v.index (header a.tab+1):=ez ▸ grown
  have prev:∀i,archive a.tab u.n≤i→i<x.index (header a.tab+1)→inRange u R i→v.index i=x.index i:=by
    intro i l m free
    exact (issued.frame.free i (by omega) (show i<z.index (header a.tab+1) by omega)).trans
      (f.same _ (by omega) free)
  have reg:Saved x v (locker R (physical u.n)) keepers:=by
    intro i mi
    change i<10 at mi
    exact (issued.frame.free _ (by unfold locker;omega)
      (show _<z.index (header a.tab+1) by have:=frame.safe;omega)).trans (f.stash i mi)
  have bank:=moved issued.live sp up (fun _ l h=>prev _ l
    (Nat.lt_of_lt_of_le h sp.high) (.inl (by unfold locker;omega)))
  have arena:=(issued.arena frame).1
  obtain ⟨y,pick,safe,slots⟩:=pickUpRun sc bank arena issued.live.live.factors.dim reg
  have after:=picked safe R a.tab u
  have endBuf:=after.buffer arena issued.live
  have grow : x.index (header a.tab+1)≤y.index (header a.tab+1):=by
    rw [safe.same _ (by omega)];exact up
  have fixed:∀i,archive a.tab u.n≤i→i<x.index (header a.tab+1)→inRange u R i→y.index i=x.index i:=
    fun _ l m free=>(safe.same _ (by omega)).trans (prev _ l m free)
  refine ⟨_,_,_,(save.seq go).seq pick,trail,endBuf,after.arena arena,
    moved endBuf sp grow (fun _ l h=>fixed _ l (Nat.lt_of_lt_of_le h sp.high)
      (.inl (by unfold locker;omega))),slots,fixed,?_,
      safe.val.trans (issued.value.trans f.value),safe.res.trans (issued.result.trans f.result),grow⟩
  intro i l h
  rw [safe.field]
  exact (issued.frame.field i l (show i<z.index (header a.tab+1) by omega)).trans (congrFun f.field _)

#print axioms dockRun
end PortEpoch.Physical.Door
