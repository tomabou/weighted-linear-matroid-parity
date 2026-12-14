import PortPriorityWitness
/-! Uniform physical endpoint pair for the two exit PCs. -/
namespace PortPriorityFirst
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

open PortClockPositive (First effort rest)
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortScanTariff (unit)
open PortBill (cost physical)
open PortOuterDebit (put)
open PortResidual (tariff)
open PortLaneActual (task)
open PortScanRecovered (pool)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open BoardCalendar (Sample)
open ParityPrice (Lex)


open PortZeroBill (note log strict saved normal immediate)

open PortClockShift (Silent Ticking Active chosenTime)
open PortZero (pulse)
open PortScanRecovered (labels roster)
open PortWalkPath (Prepared)
open PortScanArena (Arena)
open PortLaunch.Records (ptr base)
open ForestLine.Executable (Frontline Desk)
open PortLaunch (frontline)
variable {δ : Lex P} {i j : Nat}

open PortPriorityWitness (Seen tickZero shiftZero debit)
open PortClockPositive (Contact)
open PortRecordStart (Payload)
open PortZero (moved)
variable {v : Ctrl F P} {wake done : Nat} {e : Nat×Nat}

structure Encoded (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P)
    (i j : Nat) : Prop extends Seen prior δ x i j where
  payload : Payload x (base t D) (z.index 2) (moved prior δ).shot.task
  left : x.index 92=ptr (base t D) i
  right : x.index 42=ptr (base t D) j

theorem zero (h : Init (2*D.N) prior x trees)
    (event : (axisDesk t D z).discover=some (i,j))
    (left : x.index 92=ptr (base t D) i)
    (right : x.index 42=ptr (base t D) j) :
    Encoded prior 0 x i j := by
  have fire : (axisDesk t D z).discover≠none := by rw [event];intro z;cases z
  refine ⟨⟨debit ?_,?_,h.1.arena,h.1.chart.signed,.inl rfl,immediate fire,.inl rfl,
    ?_,?_,?_,h.1.chart.zero,h.1.heap.high⟩,?_,left,right⟩
  · rw [Active,tickZero];exact h.1.chart.charged
  · rw [Ticking,tickZero,shiftZero];exact h.1.chart.armed
  · rw [pulse,tickZero];exact prior.toSorted.valid
  · rw [pulse,tickZero];exact prior.toSorted.noMeet
  · rw [pulse,tickZero];exact event
  change Payload x _ _ ((pulse prior 0).ordered none prior.toSorted.sample.R prior.toSorted.sample.C)
  rw [pulse,tickZero];exact h.1.heap.words

theorem later (h : Init (2*D.N) prior y trees)
    (away : (axisDesk t D z).discover=none) {bs : Trees}
    (w : Contact prior x e bs i j) :
    Encoded prior (chosenTime prior e) x i j := by
  obtain ⟨u,p,_⟩ := w.origin
  have silent : Silent prior := prior.toSorted.valid.closed prior.toSorted.noMeet away
  refine ⟨⟨debit w.built.active,w.built.armed,w.built.arena,w.built.signed,
    .inr silent,?_,.inr ⟨p.positive,p.tick⟩,w.built.live,PortZero.noPP w.built,
    w.hit,h.1.chart.zero,w.built.heap.high⟩,w.built.heap.words,w.left,w.right⟩
  rw [strict away];exact p.tick

theorem current (h : First prior trees y x wake done) :
    ∃ δ i j, Encoded prior δ x i j ∧ (x.pc=wake ∨ x.pc=done) := by
  cases c : (axisDesk t D z).discover with
  | none =>
    obtain ⟨pc,e,b,i,j,g⟩ := h.clock c
    exact ⟨_,_,_,later h.ready c g,.inr pc⟩
  | some ij =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨rfl,pc,l,r⟩ := h.immediate _ _ c
    exact ⟨_,_,_,zero h.ready c l r,.inl pc⟩

theorem Encoded.active (h : Encoded prior δ x i j) :
    i∈(pulse prior δ).shelf.rows ∧ j∈(pulse prior δ).shelf.cols := by
  obtain ⟨_,pos,_,_,hit⟩ := h.live.discovered h.discover
  exact h.live.sparse.2 i j (PortZero.sourceHit prior δ pos hit)

theorem Encoded.answer (h : Encoded prior δ x i j) :
    128≤x.index 92 ∧ 128≤x.index 42 ∧ x.index (x.index 92+1)=i ∧
      x.index (x.index 42+1)=j := by
  have low := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have left := (moved prior δ).perm.symm.subset (List.mem_append.mpr (Or.inl h.active.1))
  have right := (moved prior δ).perm.symm.subset (List.mem_append.mpr (Or.inr h.active.2))
  rw [h.left,h.right]
  exact ⟨by unfold base ptr;omega,by unfold base ptr;omega,
    (h.payload.read i left).2.1,(h.payload.read j right).2.1⟩

#print axioms current
#print axioms Encoded.answer
end PortPriorityFirst
