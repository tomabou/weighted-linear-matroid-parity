import WordAuditLane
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

structure Batch (σ τ:State b f) (p:Nat) (xs:List Nat):Prop where
  keep:∀i,Small b i→i≠11→i≠26→(i<p ∨ p+xs.length≤i)→index τ i=index σ i
  value:Block (index τ) p xs
  cursor:index τ 26=p+xs.length
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem moveAt (room:Small b pc) (op:prog.getD pc (.ordinary .abort)=.ordinary (.mov (.ptr 26) (.reg 11)))
    (src:index σ 11=i) (dst:index σ 26=p) :
    Native.Tick C I prog (atPC σ H pc) (.step (atPC (write σ p i) H (pc+1))) 1:=by
  have e:σ.ix (idx b 26)=idx b p:=by
    have small:Small b p:=dst ▸ (σ.ix (idx b 26)).isLt
    exact Fin.ext (dst.trans (idx_eq small).symm)
  apply inst room op (R:=.step _)
  unfold dispatch si socket next go write
  simp only [idx_eq room,e]
  change index σ 11=i at src
  subst i
  rfl

theorem finished (L:Lines b pc (code pc v) prog):
    Run C I prog (atPC σ H (pc+8)) (.step (atPC (bump σ 11) H pc)) 2:=by
  have cap:Small b (pc+10):=L.cap
  exact .more (addAt (cap.down (show pc+8≤pc+10 by omega)) (L.line 8 (show 8<10 by decide)))
    (.one (jumpAt (cap.down (show pc+9≤pc+10 by omega)) (L.line 9 (show 9<10 by decide))))

theorem sent (L:Lines b pc (code pc v) prog) (low:26<p) (space:Small b (p+1))
    (src:index σ 11=i) (dst:index σ 26=p) (sm:Small b (i+1)):
    ∃τ,Run C I prog (atPC σ H (pc+6)) (.step (atPC τ H pc)) 4 ∧
      Batch σ τ p [i] ∧ index τ 11=i+1:=by
  let A:=write σ p i
  let B:=bump A 26
  let Y:=bump B 11
  have cap:Small b (pc+10):=L.cap
  have one:Native.Tick C I prog (atPC σ H (pc+6)) (.step (atPC A H (pc+7))) 1:=
    moveAt (cap.down (by omega)) (L.line 6 (show 6<10 by decide)) src dst
  have two:Native.Tick C I prog (atPC A H (pc+7)) (.step (atPC B H (pc+8))) 1:=
    addAt (cap.down (by omega)) (L.line 7 (show 7<10 by decide))
  have keep (j:Nat) (sj:Small b j) (ne:j≠11):index Y j=index B j:=
    bump_other _ (space.down (by omega)) sj ne
  have keep' (j:Nat) (sj:Small b j) (ne:j≠26):index B j=index A j:=
    bump_other _ (space.down (by omega)) sj ne
  have old (j:Nat) (sj:Small b j) (ne:j≠p):index A j=index σ j:=
    write_other _ _ (space.down (by omega)) sj ne
  have e:index A 26=p:=(old _ (space.down (by omega)) (by omega)).trans dst
  have f:index B 11=i:=(keep' _ (space.down (by omega)) (by decide)).trans
    ((old _ (space.down (by omega)) (by omega)).trans src)
  refine ⟨Y,.more one (.more two (finished L)),⟨?_,⟨?_,trivial⟩,?_,rfl,rfl⟩,?_⟩
  · intro j sj n1 n2 off
    simp only [List.length_singleton] at off
    rw [keep _ sj n1,keep' _ sj n2,old _ sj (by omega)]
  · rw [keep _ (space.down (by omega)) (by omega),keep' _ (space.down (by omega)) (by omega)]
    exact write_read _ _ (sm.down (by omega))
  · rw [keep _ (space.down (by omega)) (by decide)]
    exact (bump_read A 26 (show Small b (index A 26+1) by rw [e];exact space)).trans
      (congrArg (·+1) e)
  exact (bump_read B 11 (show Small b (index B 11+1) by rw [f];exact sm)).trans
    (congrArg (·+1) f)

#print axioms sent
end WordAudit.Pairs.Lane
