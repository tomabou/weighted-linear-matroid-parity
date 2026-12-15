import WordAfterCutNativeWide
import WordGrowRosterLabels
import WordReleaseKeys
namespace WordRAM.Native.Pane.AfterCut.Roll
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open WordRAM.Native.Low32
open WordOrbit.Address (axes advance atOld)
open WordAudit.Pairs (Realized)
open WordAudit.Schur (parent)
open WordAudit.Schur.Layer (shape slots)
open Sweeper (Pass)
open _root_.WordAudit.Schur.Layer (unused)
open RollCode (pack Tape)
open StencilPort (header)
open StencilRelink (Buffer)
open _root_.WordRAM.FieldCPU.Repair.Reseat (At)
set_option maxHeartbeats 1650000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x y:Sheet F P} {δ:ParityPrice.Lex P}
  {k top N D b j r₀:Nat} {name:Nat→Nat} {tx:WordAudit.Tick F P}
  {ticket:Pocket F P} {X:RollCode.Tape F} {h:Mem b}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "G₁" => x.line.desk.shelf
local notation "P₁" => parent x.pre.line x.book k
variable {n pc i w:Nat} {Y:Tape F} {hot:Bool}
local notation "chosen" => WordOrbit.Address.advance x y name top
local notation "R₁" => WordAudit.Schur.Layer.row x k
local notation "C₁" => WordAudit.Schur.Layer.col x k
local notation "L₀" => decide (P₁∈x.pre.line.desk.shelf.rows)
local notation "T₀" => x.pre.stamp
open _root_.WordAudit.Schur.Layer (markOffset keyRange)
open _root_.WordAudit.Foreign.Weave.Roster (oldLabels Labels)
open _root_.WordAudit.Schur.Scratch (Alias)
open PortController (grand)
open _root_.WordRAM.Native.Low32.Chrono (tracks)
open _root_.WordRAM.Native.Low32.Chrono.Tint (number)
variable {f n₀:Nat} {H:File b} {ctrl:Ctrl F P} {T:TensorBlocks.Table} {prog:List Code}
    {S:FiveStore.Store F} {X₀:Tape F}
local notation "lab" => oldLabels x y k name top
local notation "ls₁" => WordAudit.Foreign.Weave.Roster.rows D N chosen (axes y)
local notation "K₀" => markOffset x

theorem setupAt (cmp:WordAudit.Foreign.Weave.Roster.Complete X Y lab D N ls₁)
    (bit:decide (x.book.cs.length=y.book.cs.length)=hot) (dim:Y.ix 1=N):
    Setup Y.ix D N top (name DR) (name DC) R₁ C₁ hot:=by
  have same:Labels.hot lab ↔ hot=true:=by
    change x.book.cs.length=y.book.cs.length↔_
    rw [←bit,decide_eq_true_eq]
  refine ⟨dim,cmp.r17,cmp.r18,cmp.r24,?_,?_,?_,?_,fun _=>cmp.r14⟩
  · simp only [cmp.r19,Labels.newR,same];rfl
  · intro on
    rw [cmp.r20,Labels.newC,ite_eq_left (same.mpr on)];rfl
  · intro _
    rw [cmp.r12];simp only [oldLabels,Labels.row,decide_eq_true_eq,WordAudit.Schur.Layer.row]
  intro _
  rw [cmp.r13];simp only [oldLabels,Labels.col,decide_eq_true_eq,WordAudit.Schur.Layer.col]

theorem realCards (g:Geometry x y k name top hot) (fit:WordOrbit.Address.Fits x name top)
    (hi:top+2≤N) (tip:x.pre.stamp+1≤N) (sy:∀i∈axes y,i<N)
    (dir:Directory b n₀ D N X₀ x.line name) (keep:∀i,D+11*N≤i→i<D+15*N→Y.ix i=X₀.ix i)
    (src:WordAudit.Foreign.Weave.Roster.Source H.main lab) (alias₀:Alias H.main x.line name)
    (data:tracks H.main 0 N (number y.line.desk))
    (range:∀i∈axes y,(i∈axes x ∧ y.line.desk.s.g.block i=x.line.desk.s.g.block i) ∨
      (K₀≤y.line.desk.s.g.block i ∧ y.line.desk.s.g.block i<K₀+2*N)):
    Cards Y.ix H.main D N K₀ top T₀ P₁ (!L₀) y.line chosen:=by
  have names:Names H.main top T₀ P₁ (!L₀):=by
    refine ⟨src.top,src.parent,src.tip,?_⟩
    have q:=src.side
    change get H.main .gram 8 14 P₁=if L₀ then 0 else 1 at q
    rw [q];cases L₀ <;> rfl
  have blocks (i:Nat) (m:i∈axes y):
      get H.main .gram 8 0 i=(y.line.desk.s.g.block i+1:Nat):=by
    rw [data i (sy _ m),number,ite_eq_left m]
  have bound (i:Nat) (m:i∈axes y):y.line.desk.s.g.block i<K₀+2*N:=by
    rcases range i m with ⟨p,v⟩|⟨_,h⟩
    · have h:x.line.desk.s.g.block i<K₀:=Desk.spareGt (List.mem_map_of_mem p)
      omega
    exact h
  have c:=g.cards fit alias₀ names blocks (fun i m=>Nat.lt_of_lt_of_le (bound i m)
    (Nat.le_add_right (K₀+2*N) N)) (by omega) (by omega)
  refine ⟨names,c.source,blocks,bound,?_,by omega,tip⟩
  intro i m lt
  obtain ⟨u,a⟩:=(range i m).resolve_right (fun e=>Nat.not_le_of_gt lt e.1)
  have b:=fit.lt _ u
  rw [atOld _ _ _ u,a]
  exact (keep _ (by unfold address;omega) (by unfold address;omega)).trans (dir.hdr _ u).block

theorem released (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state x.pre.log δ x.pre.stamp (x.pre.stamp+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) (line:y.line=ticket.result.front)
    (bit:decide (x.book.cs.length=y.book.cs.length)=ticket.result.spent)
    (ok:PortChart.Exit.RoundState.Rotor.Ready sc u x)
    (fit:WordOrbit.Address.Fits x name top) (hi:top+2≤N) (tip:x.pre.stamp+1≤N)
    (small:∀i∈axes x.pre,i<N) (ids:∀i∈x.book.cs,i<N) (size:grand u≤N)
    (sy:∀i∈axes y,i<N) (len:(axes y).length≤N)
    (dir:Directory b n₀ D N X₀ x.line name) (frame:∀i,D+11*N≤i→i<D+15*N→X.ix i=X₀.ix i)
    (cmp:WordAudit.Foreign.Weave.Roster.Complete X Y lab D N ls₁)
    (origin:Y.ix 25=K₀) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (loc:At pc (program T pc) prog) (start:Start prog u (pack ctrl Y pc) n)
    (sp:Small b (room n N)) (endAt:pc+length T≤n)
    (buf:Buffer T S N w D Y) (high:D+32*N≤Y.ix (header T+1)) (wall:header T+5≤D)
    (cfg:Const H.env) (src:WordAudit.Foreign.Weave.Roster.Source H.main lab)
    (alias₀:Alias H.main x.line name) (data:tracks H.main 0 N (number y.line.desk)):
    ∃Z J q,Run C (env C u weights) prog (state C H (pack ctrl Y pc))
        (.step (state C J (pack ctrl Z (pc+length T)))) q ∧ q≤charge N ∧
      Directory b (room n N) D N Z y.line chosen ∧ Start prog u (pack ctrl Z (pc+length T)) (room n N) ∧
      Buffer T S N w D Z ∧ Z.mem=Y.mem ∧ Done H J N ∧
      ∀i,(i<10∨26<i)→(i<D+11*N∨D+16*N≤i)→(i<D+28*N∨D+32*N≤i)→Z.ix i=Y.ix i:=by
  have lo:=StencilQuiet.low T
  have g:=geometry r event old trail line ok name top
  have keep (i:Nat) (m:D+11*N≤i) (h:i<D+15*N):Y.ix i=X₀.ix i:=
    (cmp.frame i (by omega) (by omega) (by omega)).trans (frame i m h)
  have input:=realCards g fit hi tip sy dir keep src alias₀ data (keyRange r event old trail line small ids size)
  have finish:Y.ix 26=D+15*N+(axes y).length:=by
    rw [cmp.r26,WordAudit.Foreign.Weave.Roster.rows,List.length_map]
  have list (j i:Nat) (h:(axes y)[j]?=some i):Y.ix (order D N j)=address D N (chosen i):=by
    apply cmp.list
    rw [WordAudit.Foreign.Weave.Roster.rows,List.getElem?_map,h];rfl
  have sch:=g.scheme fit dir (by omega) hi sy len cmp.r21 finish list keep
  have set:=setupAt cmp bit buf.live.factors.dim
  exact native sc C weights H loc start sp endAt buf high wall dir.lo cfg set sch origin input

#print axioms released
end WordRAM.Native.Pane.AfterCut.Roll
