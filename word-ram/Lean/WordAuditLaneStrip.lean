import WordAuditLaneSweep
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

def setup (r:Nat):List Code:=[.ordinary (.mov (.reg r) (.reg 26)),.ordinary (.lit (.reg 11) 0)]
def one (pc r v:Nat):List Code:=setup r++code (pc+2) v

theorem setupRun (L:Lines b pc (setup r) prog) (dst:index σ 26=p) :
    Run C I prog (atPC σ H pc) (.step (atPC (write (write σ r p) 11 0) H (pc+2))) 2:=by
  subst p
  have cap:Small b (pc+2):=L.cap
  have first:Native.Tick C I prog (atPC σ H pc)
      (.step (atPC (write σ r (index σ 26)) H (pc+1))) 1:=by
    apply inst (cap.down (by omega)) (L.line 0 (show 0<2 by decide))
      (op:=.mov (.reg r) (.reg 26)) (R:=.step _)
    unfold dispatch si next go write
    simp only [Nat.add_zero,idx_eq (cap.down (show pc≤pc+2 by omega))]
    rfl
  refine .more first (.one (inst (cap.down (by omega)) (L.line 1 (show 1<2 by decide))
    (op:=.lit (.reg 11) 0) (R:=.step _) ?_))
  unfold dispatch si next go write
  simp only [idx_eq (cap.down (show pc+1≤pc+2 by omega))]
  rfl

structure Strip (σ τ:State b f) (r p:Nat) (xs:List Nat):Prop where
  keep:∀i,Small b i→i≠11→i≠r→i≠26→(i<p ∨ p+xs.length≤i)→index τ i=index σ i
  value:Block (index τ) p xs
  start:index τ r=p
  cursor:index τ 26=p+xs.length
  data:τ.data=σ.data
  out:τ.out=σ.out

def Proper (h:Mem b) (N:Nat):=∀j<N,0≤get h .gram 8 26 j ∧ get h .gram 8 26 j≤2

theorem oneRun (L:Lines b pc (one pc r v) prog) (sv:1≤v ∧ v≤2) (sr:r=24 ∨ r=25)
    (c:Const H.env) (low:26<p) (space:Small b (p+N))
    (dst:index σ 26=p) (last:index σ 19=N) (ok:Proper H.main N):
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧ q≤175*N+3 ∧
      Strip σ τ r p (pick H.main N v) ∧ index τ 11=N ∧ Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  obtain ⟨left,right⟩:=Foreign.Notify.segments L
  have step:=setupRun (C:=C) (I:=I) (H:=H) left dst
  let A:=write (write σ r p) 11 0
  have keep (i:Nat) (si:Small b i) (n1:i≠11) (n2:i≠r) : index A i=index σ i:=
    (write_other _ _ (space.down (by omega)) si n1).trans (write_other _ _ (space.down (by omega)) si n2)
  have init:index A 11=0:=write_read _ _ small_zero
  have cursor:index A 26=p:=(keep _ (space.down (by omega)) (by decide) (by omega)).trans dst
  have limit:index A 19=N:=(keep _ (space.down (by omega)) (by decide) (by omega)).trans last
  obtain ⟨τ,Y,q,path,fee,m,endAt,good,main,aux⟩:=sweep (C:=C) (I:=I) right sv c low space init cursor limit ok
  refine ⟨_,_,_,step.append path,by omega,⟨?_,m.value,?_,m.cursor,m.data,m.out⟩,endAt,good,main,aux⟩
  · intro i si n1 n2 n3 out
    exact (m.keep i si n1 n3 out).trans (keep i si n1 n2)
  rw [m.keep _ (space.down (by omega)) (by omega) (by omega) (.inl (by omega))]
  exact (write_other _ _ (space.down (by omega)) (space.down (by omega)) (by omega:r≠11)).trans
    (write_read _ _ (space.down (by omega)))

#print axioms oneRun
end WordAudit.Pairs.Lane
