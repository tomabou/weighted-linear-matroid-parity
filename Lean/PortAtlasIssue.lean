import PortAtlasChronology
/-! Lift each actual wake into the next pending receipt. The paid
scan chain is constructed inductively, not supplied for the run. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}


def Cycle.stamp (c : Cycle F P) (s : Page F P) : Cycle F P :=
  {c with ledger := put c.ledger s}

theorem insert (h : Noted t D orig c x)
    (cert : Certified D.u.m D.u.n c.ledger)
    (ss : List (Page F P)) (eq : c.ledger.log.outer=ss.map Snapshot.task)
    (axes : ∀ a∈ss++[h.sample.shot],UniqueIn a.task.xs (List.range (physical D.u.n)))
    (chain : Chain Step (ss++[h.sample.shot])) :
    let w := c.stamp h.sample.shot
    Linked D.u w.ledger (w.now D) ∧ Certified D.u.m D.u.n w.ledger ∧
      Extends c.ledger w.ledger ∧ size c.ledger<size w.ledger ∧
      Stock (physical D.u.n) (lines D.u.m D.u.n) (w.now D) w.log w.pool := by
  intro w
  obtain ⟨ledger,same⟩ := h.actual.linked
  let grow : PortOuterExtend.Growth (lines D.u.m D.u.n) ledger.record (c.now D)
      PortLedger.Event.idle := by
    rw [same]
    exact nextGrowth h.actual.names
  let schedule := PortOuterExtend.schedule ledger grow h.sample.shot ss eq axes chain
  obtain ⟨valid,ext,advance⟩ := PortOuterExtend.extend ledger grow h.sample.shot ss eq axes chain cert
  have stock := h.actual.prepared.loaded.stock
  refine ⟨⟨schedule,rfl⟩,valid,ext,advance,stock.toReady,?_⟩
  change PortFreshPairs.demand (c.now D)+c.pool.length=_
  unfold Cycle.now PortClip.pending
  rw [sameStock]
  exact stock.account

theorem issue (h : Noted t D orig c x)
    {s : Page F P} (last : Tail D b s) (ledger : b.ledger=c.ledger)
    (next : Step s h.sample.shot) :
    let w := c.stamp h.sample.shot
    Pending t D orig w x ∧ Tail D w h.sample.shot ∧
    Extends b.ledger w.ledger ∧ size b.ledger<size w.ledger := by
  intro w
  obtain ⟨valid,ls,eq,axis,p⟩ := last
  rw [ledger] at valid eq ⊢
  have ax : ∀ a∈(ls++[s])++[h.sample.shot],UniqueIn a.task.xs (List.range (physical D.u.n)) := by
    intro a m
    rcases List.mem_append.mp m with old|new
    · exact axis _ old
    obtain rfl := List.mem_singleton.mp new
    exact h.axis
  have c₁ := appendStep p next
  obtain ⟨links,paid,grow,size,fund⟩ := insert h valid (ls++[s]) eq ax c₁
  have proof : w.ledger.log.outer=((ls++[s])++[h.sample.shot]).map Snapshot.task := by
    rw [List.map_append,←eq];rfl
  refine ⟨⟨?_,h.plan,h.signed,h.order,h.oriented,h.matrix,h.bare,h.room⟩,
    ⟨paid,ls++[s],proof,ax,c₁⟩,grow,size⟩
  have v := h.actual
  have r := v.prepared.resident
  have l := v.prepared.loaded
  exact ⟨⟨⟨r.banks,r.buffer,r.old,r.empty,r.layout,r.data,r.all⟩,⟨l.space,l.stored,
    fund⟩,v.prepared.meter,v.prepared.matrix⟩,⟨v.session.desk,v.session.armed,⟨l.space,l.stored,fund⟩,
    v.session.meter,v.session.cover,v.session.reverse⟩,
    v.arena,v.owners,v.tags,v.complete,v.zero,v.names,v.phase,links⟩

#print axioms issue
end PortAtlas
