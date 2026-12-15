import WordAuditSweepTrie
import WordFieldSession
import WordFieldCommands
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
open PortChart.Exit.Sweeper (Cue)
open StencilRelink (Buffer Frame)
open FieldCPU (Start env)
open StencilShearOne (fee cmd)
variable {S T:FiveStore.Store F} {tab:TensorBlocks.Table} {q:Cue}
  {w ret:Nat} {u:Input F P} {sc:Scalars P} {weights:Ix b→Word b}

theorem literal (low:FiveStore.width S<w)
    (paid:WordField.Counted w S T [q.code F] 0 2):
    FiveStore.step S (q.code F)=some T:=by
  obtain ⟨k,e⟩:=paid.done
  rw [FiveStoreBudget.run,FiveStoreBudget.tick] at e
  cases a:FiveStore.step S (q.code F) with
  | none=>rw [a] at e;contradiction
  | some z=>
    have l:=FiveStoreBudget.step_budget a
    have h:FiveStoreBudget.credit (q.code F)=0:=by
      cases v:q.column <;>simp only [Cue.code,StencilGraft.op,v] <;>rfl
    rw [h] at l
    have no:FiveStoreBudget.rotate w z=(z,0):=
      ite_eq_right (show ¬(0<w ∧ w≤FiveStore.width z) by omega)
    rw [a,Option.map_some,no,Option.bind_some,FiveStoreBudget.run,Option.map_some] at e
    exact congrArg some (congrArg Prod.fst (Option.some.inj e))

structure FixedTape (D:Nat) (X Y:Tape F):Prop where
  eq:∀j,j<7∨j=9∨j=25∨j=26∨D≤j→Y.ix j=X.ix j

theorem FixedTape.trans {Z:Tape F} (a:FixedTape D X Y) (d:FixedTape D Y Z): FixedTape D X Z:=
  ⟨fun j p=>(d.eq j p).trans (a.eq j p)⟩

theorem FixedTape.keep (f:FixedTape D X Y) (a:Table b B N X) (lo:D≤B):Table b B N Y:=by
  refine ⟨a.low,a.hi,a.wide,(f.eq 25 (by omega)).trans a.base,?_,?_⟩
  · intro i hi;exact (f.eq _ (by omega)).trans (a.node _ hi)
  intro i hi;exact (f.eq _ (by omega)).trans (a.leaf _ hi)

theorem stepPC (a:Start prog u (pack ctrl X pc) n) (l:ret≤n+j):
    Start prog u (pack ctrl X ret) (n+j):=
  ⟨⟨l,fun i=>Nat.le_trans (a.moves.2 i) (by omega)⟩,
    Nat.le_trans a.prog (by omega),Nat.le_trans a.rows (by omega),
    Nat.le_trans a.pairs (by omega),Nat.le_trans a.columns (by omega)⟩

theorem fire (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (loc:FieldCPU.Site prog (cmd tab q.column) pc ret) (a:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+fee tab w)) (stop:ret≤n) (buf:Buffer tab S N w D X)
    (width:N≤64*w*w) (v:StencilShearScalar.Labels X q.donor q.stem q.target) (m:q.Legal N)
    (paid:WordField.Counted w S T [q.code F] 0 2):
    ∃Y k,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl Y ret))) k ∧ k≤fee tab w+1 ∧
      Start prog u (pack ctrl Y ret) (n+fee tab w) ∧
      Buffer tab T N w D Y ∧ Frame tab N D X Y ∧ FixedTape D X Y:=by
  obtain ⟨L,R,rfl,rfl⟩:=loc
  obtain ⟨Y,exec,f,fr,fix⟩:=StencilShearOne.run buf width v m.1 m.2.1 m.2.2
    (literal buf.small paid)
  obtain ⟨j,le,post,run⟩:=FieldCPU.run sc C H weights L R ret exec a sp
  have s:=stepPC (j:=fee tab w-j) post (ret:=ret) (by omega)
  rw [show n+j+(fee tab w-j)=n+fee tab w by omega] at s
  have h:=StencilQuiet.low tab
  exact ⟨Y,_,run,by omega,s,f,fr,⟨fun j p=>fix j (by omega)⟩⟩

#print axioms fire
end WordAudit.Sweep
