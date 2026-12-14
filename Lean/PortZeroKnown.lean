import PortZeroSlot
import PortZeroBand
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

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

open PortLaunch (Sorted desk actual roleRead readExact partition)
open PortPivot (phase2 root_lt resumeH atRoot rootCost clock phase2_passive low_labels)
open PortController (nonbasis)
open SinglePortStart (ordinaryLabels units)
open ParityLayout (dc)
open ParityGuard (Role)
variable {D : Job F P}

open PortLaunch.Records (base)
open PortCold (Prepared)
variable {price : Cmd} {prior : PortRosterBootPC.Ready tab price D z}

open PortClockShift (Renew)
open ParityPrice (Lex)
variable {δ : Lex P}

set_option linter.unusedSectionVars false

def single (tab : Table) (n : Nat) (t : Tree Nat Nat) :=
  40*(64*n)+11+(22*(64*n)+7+salary tab n t)

theorem singleCap (h : Renew prior δ x trees) :
    single tab D.u.n (trees true true)+3≤D.N*packet tab D.u.n := by
  have d := sizeAfter h
  have le : salary tab D.u.n (trees true true)+8≤packet tab D.u.n := by
    unfold salary packet PortScanTariff.readFee;omega
  have p : 68≤packet tab D.u.n := by unfold packet;omega
  have n := D.positive
  have pos : 1≤D.N := by unfold Job.N;omega
  have baseFee := Nat.mul_le_mul_left (D.N-1) p
  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at baseFee
  unfold single
  unfold Job.N at *
  omega

theorem knownCheck (wide : 128≤header tab) (h : Renew prior δ x trees)
    (slotAt : x.index (archive tab D.u.n+k)=j) (lt : j<D.u.m) :
    Checks D.sc D.u x (known tab k) (single tab D.u.n (trees true true))
      (expected (pulse prior δ) (base tab D) (SinglePortStart.root D.u j)) := by
  intro y e
  have a := e.renew wide h
  obtain ⟨v,g,f,rootEq,_,stop⟩ := locate D.sc (u:=D.u) a.dim a.heap.high (rangeAfter a) wide
    a.active.resident.banks.manifest.pairs D.cap
  have le : j≤D.u.n := by have := D.m;omega
  have own : v.index (archive tab D.u.n+k)=j :=
    ((e.trans f).above (by unfold archive;omega)).trans slotAt
  obtain ⟨w,l,b,same,here⟩ := slotRun D.sc (u:=D.u) (f.renew wide a).dim wide own le
  have c := f.trans b
  have t := (renewedAccount a wide).next c
  have live := (a.heap.bank true true).live.transport (c:=w.index) (fun _ q _=>c.above q)
  change Resident _ _ w.index _ (y.index (top (z.index 2) D.u.n-1)) at live
  rw [←rootEq,←same] at live
  let i := SinglePortStart.root D.u j
  have place : i∈(pulse prior δ).shelf.axes := (full prior.toSorted).subset
    (List.mem_range.mpr (by unfold i SinglePortStart.root PortController.span;omega))
  have ptrEq : w.index 42=ptr (base tab D) i := by
    rw [here,stop,a.heap.pointer]
    unfold ptr i SinglePortStart.root
    rw [D.launch];omega
  have data := (c.banks a.heap).bank true true
  have rawBound : ∀ u∈items (trees true true),raw w u<physical D.u.n := by
    intro u m
    obtain ⟨r,plus,rfl⟩ := (renewedBank a u).mp m
    have good : r∈(pulse prior δ).shelf.axes := a.live.live plus.1
    rw [t.enc.slot _ good]
    exact t.labels _ good
  obtain ⟨q,run,frame,o,valid,out⟩ := point (sc:=D.sc) true wide t.ok t.data t.room live
    (by rw [ptrEq];exact t.enc.size _ place) data.ordered rawBound
    (by rw [ptrEq,t.enc.slot _ place];exact t.labels _ place)
  refine ⟨q,g.seq (l.seq run),c.trans (Outer.ofStable frame).hold,?_⟩
  rw [answer,frame.keep 42 (by unfold fixed;decide),out,ptrEq]
  rw [ptrEq] at valid
  exact shiftedLaw h t.enc (renewedBank a) place o valid

#print axioms knownCheck
#print axioms singleCap
end PortZero
