import WordAuditLanePass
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

def clip (h:Mem b) (v:Nat) (xs:List Nat):=xs.filter fun j=>decide (get h .gram 8 26 j=v)

theorem block (L:Lines b pc (code pc v) prog) (small:1≤v ∧ v≤2)
    (c:Const H.env) (low:26<p) (space:Small b (p+r)) (sn:Small b N)
    (src:index σ 11=i) (dst:index σ 26=p) (last:index σ 19=N) (eq:i+r=N)
    (ok:∀j<N,0≤get H.main .gram 8 26 j ∧ get H.main .gram 8 26 j≤2):
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+10))) q ∧ q≤175*r+1 ∧
      Batch σ τ p (clip H.main v (List.range' i r)) ∧
      index τ 11=N ∧ Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  induction r generalizing H σ p i with
  | zero =>
    have cap:Small b (pc+10):=L.cap
    have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=19) (c:=11) (dest:=pc+10)
      (cap.down (show pc≤pc+10 by omega)) (L.line 0 (show 0<10 by decide))
    rw [show labelAt σ (.reg 19)=N from last,show labelAt σ (.reg 11)=i from src,
      ite_eq_left (by omega)] at test
    exact ⟨_,_,_,.one test,by omega,⟨fun _ _ _ _ _=>rfl,trivial,dst,rfl,rfl⟩,by omega,c,rfl,rfl⟩
  | succ r ih =>
    let f:=clip H.main v [i]
    have f1:f.length≤1:=List.length_filter_le _ _
    obtain ⟨τ,Y,q,run,fee,step,next,c',main,aux⟩:=
      once (C:=C) (I:=I) L small c low (space.down (by omega)) src dst
        (sn.down (by omega)) last (by omega) (ok _ (by omega))
    change Batch σ τ p f at step
    have cap:index τ 19=N:=(step.keep _ (space.down (by omega)) (by decide)
      (by decide) (.inl (by omega))).trans last
    obtain ⟨υ,Z,r',path,lim,rest,fin,good,same,other⟩:=ih c' (by omega)
      (space.down (by omega)) next step.cursor cap (by omega) (by rw [main];exact ok)
    rw [main] at rest
    have join:clip H.main v (List.range' i (r+1))=f++clip H.main v (List.range' (i+1) r):=by
      rw [List.range'_succ]
      change clip H.main v ([i]++List.range' (i+1) r)=_
      exact List.filter_append _ _
    rw [join]
    exact ⟨_,_,_,run.append path,by omega,step.trans rest low (space.down (by omega)),
      fin,good,same.trans main,other.trans aux⟩

theorem sweep (L:Lines b pc (code pc v) prog) (small:1≤v ∧ v≤2)
    (c:Const H.env) (low:26<p) (space:Small b (p+N))
    (src:index σ 11=0) (dst:index σ 26=p) (last:index σ 19=N)
    (ok:∀j<N,0≤get H.main .gram 8 26 j ∧ get H.main .gram 8 26 j≤2):
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+10))) q ∧ q≤175*N+1 ∧
      Batch σ τ p (pick H.main N v) ∧
      index τ 11=N ∧ Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  rw [pick,List.range_eq_range']
  exact block L small c low space (space.down (by omega)) src dst last (Nat.zero_add _) ok

#print axioms sweep
end WordAudit.Pairs.Lane
