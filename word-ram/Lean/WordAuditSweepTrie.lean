import WordFieldTrieRun
import WordBootScanInit
import WordAuditPairExport
import WordAuditPairRead
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}

structure Table (b B N:Nat) (X:Tape F):Prop where
  low:42≤B
  hi:Small b (B+2*N)
  wide:Small b (4*N)
  base:X.ix 25=B
  node:∀i<N,X.ix (B+i)=B+2*i
  leaf:∀i<N,X.ix (B+N+i)=i

theorem liftIndex (e:Small b i) (v:Small b (X.ix i)):
    index (lower b C (pack ctrl X pc)) i=X.ix i:=by
  change (idx b (X.ix (idx b i).val)).val=X.ix i
  rw [idx_eq e,idx_eq v]

theorem Table.tree (q:Table b B N X): Tree B N (lower b C (pack ctrl X pc)):=by
  refine ⟨q.low,q.hi,?_,?_⟩
  · intro j p
    rw [liftIndex (q.hi.down (by omega)) (q.hi.down (by rw [q.node _ p];omega)),q.node _ p]
  intro j p
  rw [liftIndex (q.hi.down (by omega)) (q.hi.down (by rw [q.leaf _ p];omega)),q.leaf _ p]

theorem Table.ptr (q:Table b B N X):index (lower b C (pack ctrl X pc)) 25=B:=by
  have:=q.low
  rw [liftIndex (q.hi.down (by omega)) (q.hi.down (by rw [q.base];omega)),q.base]

theorem Table.put (q:Table b B N X) (u:r≤24):Table b B N (setI X r i):=by
  have:=q.low
  refine ⟨q.low,q.hi,q.wide,?_,?_,?_⟩
  · simp [setI,ParityMachine.put,show 25≠r by omega,q.base]
  · intro j m;simp [setI,ParityMachine.put,show B+j≠r by omega,q.node _ m]
  intro j m;simp [setI,ParityMachine.put,show B+N+j≠r by omega,q.leaf _ m]

structure Kept (H J:File b):Prop where
  main:J.main=H.main
  aux:J.aux=H.aux
  regs:∀x,x≠.old→x≠.inner→x≠.outer→J.env x=H.env x

theorem Kept.trans {K:File b} (a:Kept H J) (z:Kept J K):Kept H K:=
  ⟨z.main.trans a.main,z.aux.trans a.aux,fun x d e y=>(z.regs x d e y).trans (a.regs x d e y)⟩

theorem Kept.const (a:Kept H J) (c:Const H.env):Const J.env:=by
  refine ⟨?_,?_,c.space⟩
  · unfold atReg;rw [a.regs _ (by decide) (by decide) (by decide)];exact c.one
  unfold atReg;rw [a.regs _ (by decide) (by decide) (by decide)];exact c.neg

theorem rebound (s:Small b 24) (v:Small b k) (atpc:τ.pc.val=pc)
    (f:Fixed (lower b C (pack ctrl X j)) τ H J) (ok:index τ 24=k):
    τ=lower b C (pack ctrl (setI X 24 k) pc):=by
  rw [←patch s pc k]
  have same:τ.ix=(write (lower b C (pack ctrl X pc)) 24 k).ix:=by
    funext w
    have hi:Small b w.val:=w.isLt
    have ww:idx b w.val=w:=Fin.ext (idx_eq hi)
    apply Fin.ext
    by_cases eq:w.val=24
    · have id:w=idx b 24:=Fin.ext (eq.trans (idx_eq s).symm)
      rw [id];simp only [write,ParityMachine.put,ite_true,idx_eq v]
      exact ok
    have ne:w≠idx b 24:=fun E=>eq ((congrArg Fin.val E).trans (idx_eq s))
    have q:=f.keep _ hi eq
    unfold index at q
    rw [ww] at q
    simp only [write,ParityMachine.put,ite_eq_right ne]
    exact q
  have pos:τ.pc=idx b pc:=by rw [←atpc];exact Fin.ext (idx_eq τ.pc.isLt).symm
  have dat:=f.data
  have out:=f.out
  cases τ
  apply State.mk.injEq .. |>.mpr
  exact ⟨pos,same,dat,out⟩

#print axioms rebound
end WordAudit.Sweep
