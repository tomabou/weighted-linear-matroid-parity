import WordAfterCutLap
import WordAfterCutWarm
namespace WordRAM.Native.Pane.AfterCut.Roll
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
  {b f n D N K top tip p w pc j i:Nat} {C:Codec F f} {I:InputROM b f} {u:Input F P} {sc:Scalars P}
  {y:Frontline F P} {name:Nat→Nat} {H J:File b} {T:TensorBlocks.Table} {X Y:Tape F}
  {S:FiveStore.Store F} {ctrl:Ctrl F P} {prog:List Code} {σ τ:State b f} {rev:Bool} {s t:Slots}

structure Cards (s:Slots) (h:Mem b) (D N K top tip p:Nat) (rev:Bool) (y:Frontline F P) (name:Nat→Nat):Prop where
  names:Names h top tip p rev
  source:∀i∈y.desk.shelf.axes,Source h top tip (name i) i rev
  data:∀i∈y.desk.shelf.axes,get h .gram 8 0 i=(y.desk.s.g.block i+1:Nat)
  keys:∀i∈y.desk.shelf.axes,y.desk.s.g.block i<K+2*N
  old:∀i∈y.desk.shelf.axes,y.desk.s.g.block i<K→s (address D N (name i))=y.desk.s.g.block i
  topBound:top≤N
  tipBound:tip+1≤N

theorem itemsAt (r:Ready X.ix D N y name) (cards:Cards X.ix H.main D N K top tip p rev y name)
    (start:Start prog u (pack ctrl X pc) n) (space:Small b n) (hi:D+16*N≤n):
    Items (lower b C (pack ctrl X pc)) H D N (D+15*N) top tip p K rev name y.desk.s.g.block
      y.desk.shelf.axes:=by
  have read (i:Nat) (z:i≤n):index (lower b C (pack ctrl X pc)) i=X.ix i:=
    WordAudit.Sweep.liftIndex (space.down z) (space.down (start.moves.2 i))
  have lo:=r.lo
  have len:=r.len
  refine ⟨lo,Nat.le_refl _,by omega,(read _ (by omega)).trans r.cursor,(read _ (by omega)).trans r.finish,
    ?_,?_,fun i m=>(r.size _ m).2,cards.source,cards.names,cards.data,cards.keys,?_,r.distinct⟩
  · intro j i m
    have h:=(List.getElem?_eq_some_iff.mp m).choose
    exact (read _ (by omega)).trans (r.order j i m)
  · intro i m
    have h:=(r.size _ m).2
    exact (read _ (by unfold address;omega)).trans (r.slot i m)
  intro i m v
  have h:=(r.size _ m).2
  exact (read _ (by unfold address;omega)).trans (cards.old i m v)

theorem Cards.move {h:Mem b} (a:Cards s h D N K top tip p rev y name)
    (eq:∀i∈y.desk.shelf.axes,t (address D N (name i))=s (address D N (name i))):
    Cards t h D N K top tip p rev y name:=
  ⟨a.names,a.source,a.data,a.keys,fun i m v=>(eq i m).trans (a.old i m v),a.topBound,a.tipBound⟩

theorem runTape (site:Lines b pc (cycle pc) prog)
    (start:Start prog u (pack ctrl X pc) n) (sp:Small b (n+6*N)) (endAt:pc+31≤n)
    (buf:Buffer T S N w D X) (high:D+32*N≤X.ix (header T+1))
    (ls:42≤D+11*N)
    (ready:Ready X.ix D N y name) (cards:Cards X.ix H.main D N K top tip p rev y name)
    (num:atReg H.env .terms (2*N:Nat)) (c:Const H.env)
    (tab:WordAudit.Sweep.Seed.Band.Leaves b (D+28*N) (2*N) K X) :
    ∃Y J q,Run C I prog (state C H (pack ctrl X pc)) (.step (state C J (pack ctrl Y (pc+31)))) q ∧
      q≤(cost (2*N)+2)*N+1 ∧ Directory b (n+6*N) D N Y y name ∧
      Start prog u (pack ctrl Y (pc+31)) (n+6*N) ∧ Buffer T S N w D Y ∧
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
  have items:=itemsAt (C:=C) ready cards start sz (by omega)
  have fin:K+2*N≤n:=tab.endAt ▸ (show X.ix 20≤n from start.moves.2 20)
  have anchor:index σ 17=K:=(show index σ 17=X.ix 17 from
    WordAudit.Sweep.liftIndex (sz.down (by omega)) (sz.down (start.moves.2 17))).trans tab.anchor
  obtain ⟨τ,J,q,go₀,fee,wb⟩:=cycleRun (C:=C) (I:=I) site items
    (sp.down (by have:=cards.topBound;omega))
    (sp.down (by have:=cards.tipBound;omega)) num anchor fin c tab.ptr (tab.tree (sz.down fin)) (by omega)
    (by omega) limit (sp.down (by omega))
  let Y:=liftTape X τ
  obtain ⟨dir,rest⟩:=wb.board ready start sp (by omega) ls
  have run:Run C I prog (state C H (pack ctrl X pc)) (.step (state C J (pack ctrl Y (pc+31)))) q:=by
    unfold state Y
    rw [liftEq wb.data wb.out]
    exact go₀
  have newStart:Start prog u (pack ctrl Y (pc+31)) (n+6*N):=by
    refine ⟨⟨by change pc+31≤_;omega,?_⟩,start.prog.trans (by omega),start.rows.trans (by omega),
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
end WordRAM.Native.Pane.AfterCut.Roll
