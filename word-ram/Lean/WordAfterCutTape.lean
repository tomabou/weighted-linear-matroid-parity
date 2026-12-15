import WordAfterCutReady
import WordAuditSweepWarm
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

structure Cards (h:Mem b) (N top tip p:Nat) (rev:Bool) (y:Frontline F P) (name:Nat→Nat):Prop where
  names:Names h top tip p rev
  source:∀i∈y.desk.shelf.axes,Source h top tip (name i) i rev
  data:∀i∈y.desk.shelf.axes,get h .gram 8 0 i=(y.desk.s.g.block i+1:Nat)
  keys:∀i∈y.desk.shelf.axes,y.desk.s.g.block i<N
  topBound:top≤N
  tipBound:tip+1≤N

theorem Ready.move (r:Ready s D N y name) (f:t 21=s 21) (g:t 26=s 26)
    (keep:∀i,D+11*N≤i→i<D+16*N→t i=s i):Ready t D N y name:=by
  refine ⟨r.lo,r.size,r.len,r.distinct,f.trans r.cursor,g.trans r.finish,?_,?_,?_,?_,?_⟩
  · intro j i m
    have h:=((List.getElem?_eq_some_iff.mp m).choose)
    have l:=r.len
    exact (keep _ (by unfold Pane.order;omega) (by unfold Pane.order;omega)).trans (r.order _ _ m)
  · intro i m
    have h:=(r.size _ m).2
    rw [keep _ (by unfold address;omega) (by unfold address;omega)]
    exact r.side _ m
  · intro i m
    have h:=(r.size _ m).2
    exact (keep _ (by unfold address;omega) (by unfold address;omega)).trans (r.slot i m)
  · intro i m
    have h:=(r.size _ m).1
    exact (keep _ (by unfold key;omega) (by unfold key;omega)).trans (r.ptr i m)
  intro i m e
  exact (keep _ (by unfold address;omega) (by unfold address;omega)).trans (r.absent _ m e)

theorem Ready.items (r:Ready X.ix D N y name) (cards:Cards H.main N top tip p rev y name)
    (start:Start prog u (pack ctrl X pc) n) (space:Small b n) (hi:D+16*N≤n):
    Items (lower b C (pack ctrl X pc)) H D N (D+15*N) top tip p rev name y.desk.s.g.block
      y.desk.shelf.axes:=by
  have read (i:Nat) (z:i≤n):index (lower b C (pack ctrl X pc)) i=X.ix i:=
    WordAudit.Sweep.liftIndex (space.down z) (space.down (start.moves.2 i))
  have lo:=r.lo
  have len:=r.len
  refine ⟨lo,Nat.le_refl _,by omega,(read _ (by omega)).trans r.cursor,(read _ (by omega)).trans r.finish,
    ?_,?_,fun i m=>(r.size _ m).2,cards.source,cards.names,cards.data,cards.keys,r.distinct⟩
  · intro j i m
    have h:=(List.getElem?_eq_some_iff.mp m).choose
    exact (read _ (by omega)).trans (r.order j i m)
  intro i m
  have h:=(r.size _ m).2
  exact (read _ (by unfold address;omega)).trans (r.slot i m)

theorem Writeback.board (r:Ready X.ix D N y name)
    (start:Start prog u (pack ctrl X pc) n) (sp:Small b (n+6*N)) (hi:D+16*N≤n)
    (ls:42≤D+11*N) (wri:Writeback (lower b C (pack ctrl X pc)) τ H J D N n name y.desk.s.g.block y.desk.shelf.axes):
    let Y:=liftTape X τ
    Directory b (n+6*N) D N Y y name ∧
      ∀i,(i<21∨24<i)→(i<D+11*N∨D+14*N≤i)→Y.ix i=X.ix i:=by
  intro Y
  have space:=sp.down (Nat.le_add_right n _)
  have read (i:Nat) (z:Small b i) (q:i<21∨24<i)
      (ne:∀j∈y.desk.shelf.axes,i≠address D N (name j)):Y.ix i=X.ix i:=by
    have h:Y.ix i=index τ i:=ite_eq_left z
    exact h.trans ((wri.frame _ z q ne).trans (WordAudit.Sweep.liftIndex z (space.down (start.moves.2 i))))
  have no (i:Nat) (q:i<21∨24<i) (m:i<D+11*N∨D+14*N≤i):Y.ix i=X.ix i:=by
    by_cases z:Small b i
    · apply read i z q
      intro j mj
      have h:=(r.size j mj).2
      unfold address;omega
    exact ite_eq_right (show ¬i<2^b from z)
  have lo:=r.lo
  refine ⟨⟨by omega,by omega,sp,?_,?_,?_,?_⟩,no⟩
  · intro i m
    have sz:=(r.size i m).2
    have v:Small b (address D N (name i)+2):=space.down (by unfold address;omega)
    refine ⟨by unfold address;omega,by unfold address;omega,v,?_,?_,?_,by omega⟩
    · exact (show Y.ix (address D N (name i))=index τ (address D N (name i))
        from ite_eq_left (show address D N (name i)<2^b from v.down (by omega))).trans (wri.body i m)
    · rw [read _ (v.down (by omega)) (by unfold address;omega) (by intro j _;unfold address;omega)]
      exact r.side _ m
    exact (read _ v (by unfold address;omega) (by intro j _;unfold address;omega)).trans (r.slot i m)
  · intro i m e
    exact (read _ (space.down (by unfold address;omega)) (by unfold address;omega)
      (by intro j _;unfold address;omega)).trans (r.absent i m e)
  · intro i m
    exact (no _ (by unfold key;omega) (by unfold key;omega)).trans (r.ptr i m)
  intro j i m
  exact (no _ (by unfold Pane.order;omega) (by unfold Pane.order;omega)).trans (r.order j i m)

#print axioms Ready.items
#print axioms Writeback.board
end WordRAM.Native.Pane.AfterCut
