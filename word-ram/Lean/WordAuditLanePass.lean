import WordAuditLaneStep
namespace WordAudit.Pairs.Lane
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Native.Low32 Lean.Grind
open WordWide (lit)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (Lines index)
open PeelArray (Block)
set_option maxHeartbeats 960000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc v p i j k N q r z y:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {H Y:File b} {prog:List Code}
  {a d:Expr} {m n:Int} {xs:List Nat}

variable {ys:List Nat}

theorem Batch.trans (a:Batch σ τ p xs) (b':Batch τ υ (p+xs.length) ys)
    (lo:26<p) (room:Small b (p+xs.length)) :Batch σ υ p (xs++ys):=by
  refine ⟨?_,Block.join (a.value.copy ?_) b'.value,?_,b'.data.trans a.data,b'.out.trans a.out⟩
  · intro i si n1 n2 off
    rw [List.length_append] at off
    exact (b'.keep _ si n1 n2 (by omega)).trans (a.keep _ si n1 n2 (by omega))
  · intro i le lt
    exact b'.keep _ (room.down (by omega)) (by omega) (by omega) (.inl lt)
  rw [b'.cursor,List.length_append,Nat.add_assoc]

theorem once (L:Lines b pc (code pc v) prog) (small:1≤v ∧ v≤2)
    (c:Const H.env) (low:26<p) (space:Small b (p+1))
    (src:index σ 11=i) (dst:index σ 26=p) (sm:Small b (i+1))
    (last:index σ 19=N) (lt:i<N)
    (ok:0≤get H.main .gram 8 26 i ∧ get H.main .gram 8 26 i≤2):
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y pc)) q ∧ q≤175 ∧
      Batch σ τ p ([i].filter fun j=>decide (get H.main .gram 8 26 j=v)) ∧
      index τ 11=i+1 ∧ Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  have cap:Small b (pc+10):=L.cap
  have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=19) (c:=11) (dest:=pc+10)
    (cap.down (show pc≤pc+10 by omega)) (L.line 0 (show 0<10 by decide))
  rw [show labelAt σ (.reg 19)=N from last,show labelAt σ (.reg 11)=i from src,
      ite_eq_right (by omega)] at test
  obtain ⟨q,path,fee⟩:=decideAt (C:=C) (I:=I) L small c src ok
  let A:=save H .ti i
  have good:Const A.env:=⟨c.one,c.neg,c.space⟩
  by_cases hit:get H.main .gram 8 26 i=v
  · rw [act,ite_eq_left hit] at path
    obtain ⟨τ,r,data,next⟩:=sent (H:=A) (C:=C) (I:=I) L low space src dst sm
    exact ⟨_,_,_,.more test (path.append r),by omega,by simpa [hit] using data,next,good,rfl,rfl⟩
  rw [act,ite_eq_right hit] at path
  have keep (j:Nat) (sj:Small b j) (ne:j≠11):index (bump σ 11) j=index σ j:=
    bump_other _ (space.down (by omega)) sj ne
  refine ⟨_,_,_,.more test (path.append (finished L)),by omega,?_,?_,good,rfl,rfl⟩
  · simp [hit]
    exact ⟨fun i si n _ _=>keep i si n,trivial,
      (keep _ (space.down (by omega)) (by decide)).trans dst,rfl,rfl⟩
  exact (bump_read σ 11 (show Small b (index σ 11+1) by rw [src];exact sm)).trans (congrArg (·+1) src)

#print axioms once
end WordAudit.Pairs.Lane
