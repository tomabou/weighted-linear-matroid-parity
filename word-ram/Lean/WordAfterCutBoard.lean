import WordAfterCutTape
namespace WordRAM.Native.Pane.AfterCut
open WordAudit.Foreign.Weave
open Lean.Grind ParityCode ForestLine.Executable
open WordRAM Native Ordinary FieldCPU Low32
open _root_.WordRAM.Native.Probe (Lines index)
open _root_.WordRAM.FieldCPU.Arena (liftTape preserve pinned)
open RollCode (pack Tape)
open StencilRelink (Buffer)
open StencilPort (header)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n D N top tip p w pc j i:Nat} {C:Codec F f} {I:InputROM b f} {u:Input F P} {sc:Scalars P}
  {y:Frontline F P} {name:Nat→Nat} {H J:File b} {T:TensorBlocks.Table} {X Y:Tape F}
  {S:FiveStore.Store F} {ctrl:Ctrl F P} {prog:List Code} {σ τ:State b f} {rev:Bool} {s t:Slots}

theorem liftEq (dat:τ.data=(lower b C (pack ctrl X pc)).data) (out:τ.out=(lower b C (pack ctrl X pc)).out) :
    lower b C (pack ctrl (liftTape X τ) j)=go τ j:=by
  have eq:(fun i : Ix b => idx b ((liftTape X τ).ix i.val))=τ.ix:=by
    funext i
    have v:(liftTape X τ).ix i.val=index τ i.val:=ite_eq_left i.isLt
    have e:idx b i.val=i:=Fin.ext (idx_eq i.isLt)
    rw [v,index,e]
    exact Fin.ext (idx_eq (τ.ix i).isLt)
  change State.mk (idx b j) (fun i : Ix b => idx b ((liftTape X τ).ix i.val)) _ _=_
  rw [eq]
  unfold go
  rw [dat,out]
  rfl

theorem runTape (site:Lines b pc (cycle pc) prog)
    (start:Start prog u (pack ctrl X pc) n) (sp:Small b (n+6*N)) (endAt:pc+28≤n)
    (buf:Buffer T S N w D X) (high:D+62*N≤X.ix (header T+1))
    (ls:42≤D+11*N)
    (ready:Ready X.ix D N y name) (cards:Cards H.main N top tip p rev y name)
    (num:atReg H.env .terms N) (c:Const H.env)
    (tab:WordAudit.Sweep.Table b (D+60*N) N X) :
    ∃Y J q,Run C I prog (state C H (pack ctrl X pc)) (.step (state C J (pack ctrl Y (pc+28)))) q ∧
      q≤(cost N+2)*N+1 ∧ Directory b (n+6*N) D N Y y name ∧
      Start prog u (pack ctrl Y (pc+28)) (n+6*N) ∧ Buffer T S N w D Y ∧
      Y.mem=X.mem ∧ Banked H J ∧
      ∀i,(i<21∨24<i)→(i<D+11*N∨D+14*N≤i)→Y.ix i=X.ix i:=by
  let σ:=lower b C (pack ctrl X pc)
  have sz:Small b n:=sp.down (by omega)
  have limit:Capped (index σ) n:=by
    apply Restart.capped
    intro j hj
    rw [show index σ j=X.ix j from WordAudit.Sweep.liftIndex hj (sz.down (start.moves.2 j))]
    exact start.moves.2 j
  have hX:=start.moves.2 (header T+1)
  change X.ix (header T+1)≤n at hX
  have len:=ready.len
  have items:=ready.items (C:=C) cards start sz (by omega)
  obtain ⟨τ,J,q,go₀,fee,wb⟩:=cycleRun (C:=C) (I:=I) site items
    (sp.down (by have:=cards.topBound;omega))
    (sp.down (by have:=cards.tipBound;omega)) num c tab.ptr tab.tree (by omega)
    (by omega) limit (sp.down (by omega))
  let Y:=liftTape X τ
  obtain ⟨dir,rest⟩:=wb.board ready start sp (by omega) ls
  have run:Run C I prog (state C H (pack ctrl X pc)) (.step (state C J (pack ctrl Y (pc+28)))) q:=by
    unfold state Y
    rw [liftEq wb.data wb.out]
    exact go₀
  have newStart:Start prog u (pack ctrl Y (pc+28)) (n+6*N):=by
    refine ⟨⟨by change pc+28≤_;omega,?_⟩,start.prog.trans (by omega),start.rows.trans (by omega),
      start.pairs.trans (by omega),start.columns.trans (by omega)⟩
    intro i
    change Y.ix i≤n+6*N
    unfold Y liftTape
    dsimp only
    split
    · exact (wb.cap _).trans (by omega)
    exact (start.moves.2 i).trans (by omega)
  have ybuf:Buffer T S N w D Y:=by
    have lo:=StencilQuiet.low T
    refine preserve (Y:=Y) buf ?_ rfl
    intro i hi
    unfold pinned at hi
    exact rest i (by omega) (by omega)
  exact ⟨Y,J,q,run,fee.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _),dir,newStart,
    ybuf,rfl,wb.signed,rest⟩

#print axioms runTape
end WordRAM.Native.Pane.AfterCut
