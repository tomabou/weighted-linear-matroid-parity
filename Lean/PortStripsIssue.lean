import PortStripsRise
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}


structure Charged (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (prev : PortPrefix.Book F P) : Prop where
  ready : Pending t D R d S s x r A rs E c
  history : Tail D c ready.state.page.shot
  paid : c.ledger=put prev ready.state.page.shot

theorem Done.insert (h : Done t D R d S s x r A rs E c) (ss : List (Page F P))
    (eq : c.ledger.log.outer=ss.map Snapshot.task)
    (axis : ∀ a∈ss++[h.state.page.shot],UniqueIn a.task.xs (List.range (physical D.u.n)))
    (chain : Chain Step (ss++[h.state.page.shot])) :
    let w := c.stamp h.state.page.shot
    Nonempty (Invoiced D.u w.ledger (w.now D)) ∧ Certified D.u.m D.u.n w.ledger ∧
      PortFreshLog.Stock (physical D.u.n) (lines D.u.m D.u.n) (w.now D) w.log w.pool := by
  intro w
  obtain ⟨b⟩ := h.stable
  let ledger := b.ledger
  have same : ledger.record=c.old D := b.record
  let grow : PortOuterExtend.Growth (lines D.u.m D.u.n) ledger.record (c.now D)
      PortLedger.Event.idle := by
    rw [same]
    exact nextGrowth h.state.circuit.names
  let schedule := PortOuterExtend.schedule ledger grow h.state.page.shot ss eq axis chain
  have cert := h.state.circuit.linked.certified h.state.circuit.prepared.resident.old
  have valid := (PortOuterExtend.extend ledger grow h.state.page.shot ss eq axis chain cert).1
  have stock := h.state.circuit.prepared.loaded.stock
  have after : schedule.searches=PortOuterExtend.ins ledger.searches ledger.record.out.length
      PortLedger.Event.idle := by
    change PortOuterExtend.ins ledger.searches
      (ledger.record.out.map PortLedger.Outside.event).length _=_
    rw [List.length_map]
  refine ⟨⟨⟨schedule,rfl,PortCue.pushWindow b.tail schedule grow.length after⟩⟩,
    valid,stock.toReady,?_⟩
  change PortFreshPairs.demand (c.now D)+c.pool.length=_
  unfold Cycle.now PortClip.pending
  rw [sameStock]
  exact stock.account

theorem Done.issue (h : Done t D R d S s x r A rs E c) {last : Page F P}
    (prior : Tail D b last) (same : b.ledger.log.outer=c.ledger.log.outer)
    (next : Step last h.state.page.shot) :
    Charged t D R d S s x r A rs E (c.stamp h.state.page.shot) c.ledger := by
  obtain ⟨_,ls,eq,axis,p⟩ := prior
  rw [same] at eq
  have ax : ∀ a∈(ls++[last])++[h.state.page.shot],UniqueIn a.task.xs (List.range (physical D.u.n)) := by
    intro a m
    rcases List.mem_append.mp m with old|new
    · exact axis _ old
    obtain rfl := List.mem_singleton.mp new
    exact h.state.axis
  have c₁ := appendStep p next
  obtain ⟨⟨invoice⟩,paid,fund⟩ := h.insert (ls++[last]) eq ax c₁
  let w := c.stamp h.state.page.shot
  have proof : w.ledger.log.outer=((ls++[last])++[h.state.page.shot]).map Snapshot.task := by
    rw [List.map_append,←eq];rfl
  have head := h.state
  have circuit := head.circuit
  have rr := circuit.prepared.resident
  have l := circuit.prepared.loaded
  refine ⟨⟨⟨?_,head.shape,head.signed⟩,h.clear,h.owns,⟨invoice⟩⟩,
    ⟨paid,ls++[last],proof,ax,c₁⟩,rfl⟩
  exact ⟨⟨⟨rr.banks,rr.buffer,rr.old,rr.empty,rr.layout,rr.data,rr.all⟩,⟨l.space,l.stored,
    fund⟩,circuit.prepared.meter,circuit.prepared.matrix⟩,⟨circuit.session.desk,
    circuit.session.armed,⟨l.space,l.stored,fund⟩,circuit.session.meter,circuit.session.cover,
    circuit.session.reverse⟩,circuit.arena,circuit.owners,circuit.tags,circuit.complete,
    circuit.zero,circuit.names,circuit.phase,invoice.ledger,invoice.record⟩

#print axioms Done.issue
end PortStrips
