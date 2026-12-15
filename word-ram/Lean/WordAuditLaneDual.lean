import WordAuditLaneStrip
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
def scan (pc:Nat):=one pc 24 1++one (pc+12) 25 2
structure Dual (σ τ:State b f) (p N:Nat) (xs ys:List Nat):Prop where
  keep:∀i,Small b i→i≠11→(i<24 ∨ 26<i)→(i<p ∨ p+xs.length+ys.length≤i)→index τ i=index σ i
  left:Block (index τ) p xs
  right:Block (index τ) (p+xs.length) ys
  start:index τ 24=p
  part:index τ 25=p+xs.length
  last:index τ 26=p+xs.length+ys.length
  low:index τ 11=N
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem together (a:Strip σ τ 24 p xs) (c:Strip τ υ 25 (p+xs.length) ys)
    (lo:26<p) (room:Small b (p+2*N)) (bound:xs.length+ys.length≤N) (exit:index υ 11=N) :
    Dual σ υ p N xs ys:=by
  refine ⟨?_,a.value.copy ?_,c.value,?_,c.start,c.cursor,exit,c.data.trans a.data,c.out.trans a.out⟩
  · intro i si ne region outer
    exact (c.keep _ si ne (by omega) (by omega) (by omega)).trans
      (a.keep _ si ne (by omega) (by omega) (by omega))
  · intro i le lt
    exact c.keep _ (room.down (by omega)) (by omega) (by omega) (by omega) (.inl lt)
  exact (c.keep _ (room.down (by omega)) (by decide) (by decide) (by decide) (.inl (by omega))).trans a.start

theorem scanRun (L:Lines b pc (scan pc) prog)
    (c:Const H.env) (low:26<p) (space:Small b (p+2*N))
    (dst:index σ 26=p) (last:index σ 19=N) (ok:Proper H.main N)
    (bound:(pick H.main N 1).length+(pick H.main N 2).length≤N):
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+24))) q ∧ q≤350*N+6 ∧
      Dual σ τ p N (pick H.main N 1) (pick H.main N 2) ∧
      Const Y.env ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  obtain ⟨left,right⟩:=Foreign.Notify.segments L
  obtain ⟨τ,A,q,run,fee,step,_,next,main,aux⟩:=oneRun (C:=C) (I:=I)
    left (by decide) (.inl rfl) c low (space.down (by omega)) dst last ok
  have lim:index τ 19=N:=
    (step.keep _ (space.down (by omega)) (by decide) (by decide) (by decide) (.inl (by omega))).trans last
  have rowLe:(pick H.main N (↑(1:Nat))).length≤N:=Nat.le_trans (Nat.le_add_right _ _) bound
  obtain ⟨υ,Y,r,path,bill,e,exitAt,good,same,other⟩:=oneRun (C:=C) (I:=I)
    right (by decide) (.inr rfl) next (by omega) (space.down (by omega))
      step.cursor lim (by rw [main];exact ok)
  rw [main] at e
  exact ⟨_,_,_,run.append path,by omega,together step e low space bound exitAt,good,
    same.trans main,other.trans aux⟩

#print axioms scanRun
end WordAudit.Pairs.Lane
