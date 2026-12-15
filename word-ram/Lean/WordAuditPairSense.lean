import WordAuditPairSchur
import WordFieldChartNative
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding one
open PortScanArena (lift liftRun)
open StencilShearScalar (Preserve Saved)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z : Ctrl F P} {sc:Scalars P} {u:Input F P}
  {s:Store F} {t:Table} {N w D i j d r k a c:Nat}

def sense (t:Table):Cmd:=
  lift (one t 24 25) ;;ₚ
  fork (.zero (.reg 0))
    (lift (one t 25 24) ;;ₚ
      fork (.zero (.reg 0)) (block [.lit 21 0]) (block [.lit 21 1]))
    (block [.lit 21 1])

def price (t:Table) (w:Nat):Nat:=2*charge t w+5

def mark (x:Ctrl F P) (j:Nat):Ctrl F P:=setI x 21 j

theorem kept (x:Ctrl F P) (v:Nat):Preserve (tape x) (tape (mark x v)):=by
  refine ⟨?_,fun _ _ _=>rfl⟩
  intro i hi
  unfold Saved at hi
  change (setI x 21 v).index i=x.index i
  exact set_ne x _ (by omega)

open ForestLine (Touch)
local notation "sch" => ParityBud.schur (FiveStore.eval s) d r

theorem both (sc:Scalars P) (u:Input F P)
    (b:Buffer t s N w D (tape x)) (room:N≤64*w*w)
    (ld:x.index 22=d) (lr:x.index 23=r) (hd:d<N) (hr:r<N)
    (nz:FiveStore.eval s d r≠0)
    (li:x.index 24=i) (lj:x.index 25=j) (hi:i<N) (hj:j<N):
    ∃ y,Runs sc u (sense t) x y (price t w) ∧ Preserve (tape x) (tape y) ∧
      (y.index 21=if (sch) i j≠0 ∨ (sch) j i≠0 then 1 else 0):=by
  obtain ⟨A,q,f,v⟩:=computed b room ld lr hd hr nz (by decide:22≤24) (by decide:22≤25)
    li lj hi hj
  let L:=RollCode.pack x A x.pc
  have e:Runs sc u (lift (one t 24 25)) x L (charge t w):=liftRun sc u q
  by_cases left:(sch) i j=0
  · have u₁:L.field 0=0:=v.trans left
    obtain ⟨B,q',g,v'⟩:=computed (f.live b) room
      ((f.fixed 22 (by unfold Saved;decide)).trans ld)
      ((f.fixed 23 (by unfold Saved;decide)).trans lr)
      hd hr nz (by decide:22≤25) (by decide:22≤24)
      ((f.fixed 25 (by unfold Saved;decide)).trans lj)
      ((f.fixed 24 (by unfold Saved;decide)).trans li) hj hi
    let R:=RollCode.pack L B L.pc
    have e':Runs sc u (lift (one t 25 24)) L R (charge t w):=liftRun sc u q'
    by_cases right:(sch) j i=0
    · have u₂:R.field 0=0:=v'.trans right
      have a:Runs sc u (block [.lit 21 0]) R (mark R 0) 1:=straight sc u R _
      refine ⟨mark R 0,(e.seq (Runs.yes (d:=.zero (.reg 0)) u₁
        (e'.seq (Runs.yes (d:=.zero (.reg 0)) u₂ a _)) _)).mono (by unfold price;omega),
        (f.trans g).trans (kept R 0),?_⟩
      rw [ite_eq_right (by simp [left,right])];rfl
    have u₂:R.field 0≠0:=fun h=>right (v'.symm.trans h)
    have a:Runs sc u (block [.lit 21 1]) R (mark R 1) 1:=straight sc u R _
    refine ⟨mark R 1,(e.seq (Runs.yes (d:=.zero (.reg 0)) u₁
      (e'.seq (Runs.no (d:=.zero (.reg 0)) u₂ a _)) _)).mono (by unfold price;omega),
      (f.trans g).trans (kept R 1),?_⟩
    rw [ite_eq_left (Or.inr right: (sch) i j≠0 ∨ (sch) j i≠0)];rfl
  have u₁:L.field 0≠0:=fun h=>left (v.symm.trans h)
  have a:Runs sc u (block [.lit 21 1]) L (mark L 1) 1:=straight sc u L _
  refine ⟨mark L 1,(e.seq (Runs.no (d:=.zero (.reg 0)) u₁ a _)).mono (by unfold price;omega),
    f.trans (kept L 1),?_⟩
  rw [ite_eq_left (Or.inl left: (sch) i j≠0 ∨ (sch) j i≠0)];rfl


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)

theorem clean_sense (t:Table):Clean (sense t):=by
  have z (n:Nat):Clean (block [.lit 21 n]):=by
    intro pc
    simp only [PortChart.block]
    repeat first | apply clean.cat | apply clean.one rfl | exact fun _ h=>False.elim (List.not_mem_nil h)
  exact Clean.seq (Clean.lift _) (Clean.fork (fun _=>rfl)
    (Clean.seq (Clean.lift _) (Clean.fork (fun _=>rfl) (z 0) (z 1))) (z 1))

variable {b f n ret:Nat}
theorem native (sc:Scalars P) (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (front back:List Native.Code)
    (buf:Buffer t s N w D (tape x)) (room:N≤64*w*w)
    (ld:x.index 22=d) (lr:x.index 23=r) (hd:d<N) (hr:r<N)
    (nz:FiveStore.eval s d r≠0)
    (li:x.index 24=i) (lj:x.index 25=j) (hi:i<N) (hj:j<N)
    (pre:Start (code (sense t) front ret back) u (jump x front.length) n)
    (retOk:ret≤n) (space:Small b (n+price t w)):
    ∃ (y:Ctrl F P) (l:Nat),
      Native.Run C ⟨image b C u,weights⟩ (code (sense t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) l ∧
      l≤price t w+1 ∧ Preserve (tape x) (tape y) ∧ Buffer t s N w D (tape y) ∧
      (y.index 21=if (sch) i j≠0 ∨ (sch) j i≠0 then 1 else 0) ∧
      Start (code (sense t) front ret back) u (jump y ret) (n+price t w):=by
  obtain ⟨y,q,fixed,key⟩:=both sc u buf room ld lr hd hr nz li lj hi hj
  obtain ⟨l,fee,done,path⟩:=ChartNative.run C H weights front back ret (sense t) (clean_sense t)
    q pre space
  have grow (m:Nat) (h:m≤n+l):m≤n+price t w:=Nat.le_trans h (Nat.add_le_add_left fee _)
  refine ⟨y,l+1,path,Nat.add_le_add_right fee 1,fixed,fixed.live buf,key,?_⟩
  exact ⟨⟨by change ret≤_;omega,fun k=>grow _ (done.moves.2 k)⟩,
    grow _ done.prog,grow _ done.rows,grow _ done.pairs,grow _ done.columns⟩

#print axioms both
#print axioms native
end WordAudit.Schur
