import PortZeroPass
import PortColdStage

/-! The actual ordered detector may overwrite the scratch fields
0,1,2. Its post-state still satisfies every cold-scene invariant, including
pricing payloads, sequence order, seed sentinels and hot pointers. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortRecordStart (Issued Payload)
variable {task : FiveScan.Task Nat Nat (Lex P) F}

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.issued (f : Hold x y) (a : Issued x R task) : Issued y R task := by
  have lo := a.low
  have hi := a.high
  have first := a.mid
  have second := a.stop
  have eq := a.link
  have len := a.count
  have l := f.keep 27 (by unfold fixed;decide) (by decide)
  have m := f.keep 28 (by unfold fixed;decide) (by decide)
  have k := f.keep 29 (by unfold fixed;decide) (by decide)
  have r := f.keep 30 (by unfold fixed;decide) (by decide)
  refine ⟨by omega,by omega,?_,?_,?_,by omega,by omega,by omega,by omega⟩
  · rw [l];exact a.rows.copy (fun _ _ _=>f.above (by omega))
  · rw [k];exact a.cols.copy (fun _ _ _=>f.above (by omega))
  rw [l];exact a.data.copy (fun _ _ _=>f.above (by omega))

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.payload (f : Hold x y) (a : Payload x p R task) : Payload y p R task := by
  refine ⟨a.small,?_⟩
  intro i m
  have lo := (a.small _ m).1
  obtain ⟨q,r,e⟩ := a.read i m
  exact ⟨(f.above lo).trans q,(f.above (show 100≤ptr p i+1 by omega)).trans r,
    (f.prices lo).trans e⟩

omit [Field F] [IntModule P] [DecidableLE P] in
theorem Hold.stable (f : Hold x y) {xs : List Nat}
    (a : PortRecordBank.Stable x n R p xs b t) : PortRecordBank.Stable y n R p xs b t := by
  have lo := a.low
  have begin : R≤PortRecordBank.strip R n := Nat.le_add_right _ _
  obtain ⟨l,r⟩ := a.room
  have equal (i) (m : i∈items t) : key y i=key x i := f.prices (a.present m).1
  refine ⟨⟨lo,a.small,a.room,?_,?_,?_,?_,?_,a.perm,?_,?_,a.good,a.height⟩,?_⟩
  · rw [f.above (i:=top R n-1) (by omega),
      f.above (i:=PortRecordBank.cell R n xs.length) (by omega),a.ptr]
  · rw [f.above (i:=top R n-2) (by omega),a.base]
  · rw [f.above (i:=top R n-3) (by omega),a.length]
  · rw [f.above (i:=top R n-4) (by omega),a.address]
  · exact a.data.copy (fun i _ _ => f.above (by omega))
  · exact a.ordered.imp_of_mem (by intro i j mi mj le;rw [equal i mi,equal j mj];exact le)
  · rw [f.above (i:=top R n-1) (by omega)]
    exact a.live.transport (fun _ k _=>f.above k)
  exact List.Pairwise.imp_of_mem (by intro i j mi mj e;rw [equal i mi,equal j mj];exact e) a.ties

omit [Field F] [IntModule P] in
theorem Hold.banks (f : Hold x y) (a : Banks x n R p task trees) :
    Banks y n R p task trees :=
  ⟨(f.keep 23 (by unfold fixed;decide) (by decide)).trans a.pointer,
    (f.keep 97 (by unfold fixed;decide) (by decide)).trans a.high,
    f.issued a.send,f.payload a.words,fun i j=>⟨f.stable (a.bank i j).toStable,(a.bank i j).exactOrder⟩⟩

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {D : Job F P} {price : Cmd}
    {prior : PortRosterBootPC.Ready tab price D x}

theorem Hold.ready (f : Hold y z) (wide : 128≤header tab)
    (h : PortScanRecovered.Ready prior y trees) : PortScanRecovered.Ready prior z trees := by
  have g := f.protect (R:=x.index 2) (u:=D.u) wide
  have v := h.chart
  have ar := h.arena
  refine ⟨g.arena ar,
    ⟨g.prepared ar v.first,g.prepared ar v.charged,g.session ar v.armed,v.zero,v.vacant,
      g.signed ar v.signed,?_⟩,f.banks h.heap,(f.keep 27 (by unfold fixed;decide) (by decide)).trans h.first,
    by rw [f.keep 30 (by unfold fixed;decide) (by decide)];exact h.last⟩
  intro i m
  have mem : i∈prior.toSorted.sample.shot.task.xs := prior.toSorted.sample.perm.symm.subset m
  obtain ⟨l,r,_⟩ := v.items i m
  exact ⟨l,r,((f.banks h.heap).words.read i mem)⟩

theorem Hold.cold (f : Hold y z) (wide : 128≤header tab)
    (h : PortCold.Prepared prior y trees) : PortCold.Prepared prior z trees := by
  have lo : 100≤(PortSeedPair.zone prior).Q := by
    obtain ⟨l,b,c,_⟩ := h.board.cache.sep.levels;exact Nat.le_trans l (Nat.le_trans b c)
  exact ⟨⟨⟨f.ready wide h.toReady,
    h.board.next (PortSeedPair.ready h.toReady).low (fun _ l=>f.above l)⟩,
    (f.keep 80 (by unfold fixed;decide) (by decide)).trans h.base,
    (f.keep 82 (by unfold fixed;decide) (by decide)).trans h.stop,
    (f.keep 70 (by unfold fixed;decide) (by decide)).trans h.total,
    h.padding.copy (fun _ _ _=>f.above (by omega))⟩,
    fun _ l r=>(f.above l).trans (h.markers _ l r),
    (f.keep 60 (by unfold fixed;decide) (by decide)).trans h.floor⟩

#print axioms Hold.cold
end PortZero
