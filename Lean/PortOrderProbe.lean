import PortOrderKeep
import PortPrimePC
/-! All actual post-wake states have the two displaced columns and two
displaced rows needed by the fixed order-restoring detector. The result
preserves the four banks, the edit buffer and the frontier witnesses. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRole (Primed afterDesk)
open PortDiscoveryWake (Lit)
open ParityRectRun
open PortPrimePC (Landed)
open ParityPrice (Lex)
open PortScanArena (mark)
variable {price : Cmd} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
  {δ : Lex P}

theorem current (prior : PortRosterBootPC.Ready t price D orig) (δ : Lex P) (i j : Nat) :
    Order D (afterDesk prior δ i j) :=
  ⟨PortZero.startupRows prior.toSorted,PortZero.startupCols prior.toSorted⟩

theorem oriented (prior : PortRosterBootPC.Ready t price D orig) (δ : Lex P) (i j : Nat) :
    (afterDesk prior δ i j).Oriented := 
  PortZero.launchOriented prior.toSorted

theorem Bridge.primed (g : Bridge D.u.n (orig.index 2) x y)
    (wide : 128≤header t) (h : Primed prior δ x i j trees) :
    Primed prior δ y i j trees := by
  have p := g.protect (u:=D.u) wide
  obtain ⟨a,b⟩ := Plan.lowAt h.panel
  have lb : 100≤orig.index 2 := by omega
  have lim : 108≤room D.u.n (orig.index 2) := by
    have := D.positive;unfold room physical;omega
  refine ⟨h.circuit.keep p ?_,g.words lb h.words,?_,p.signed h.circuit.arena h.signed,
    (g.low lb (by decide) (by decide)).trans h.high,
    (g.low lb (by decide) (by decide)).trans h.dim,g.banks lb h.heap,
    (g.low lb (by decide) (by decide)).trans h.first,?_⟩
  · intro k l r
    unfold PortScanArena.mark at l r
    exact g.early (by omega) (by unfold room;omega)
  · unfold PortClockShift.pair;rw [g.early (i:=106) (by omega) (by omega),
      g.early (i:=107) (by omega) (by omega)];exact h.pair
  rw [g.low lb (i:=30) (by decide) (by decide)];exact h.last

structure Observed (prior : PortRosterBootPC.Ready t price D orig) (δ : Lex P)
    (y : Ctrl F P) (i j : Nat) (trees : Trees) : Prop extends Primed prior δ y i j trees where
  answer : PortZero.answer y=(PortZero.post (afterDesk prior δ i j)).map
    (PortScanLift.edge (base t D))
  origin : ∃ x,Lit prior δ x i j ∧
    ∀ l,orig.index 2+24*D.N≤l → l<orig.index 2+272*D.N ∨ orig.index 2+281*D.N≤l →
      y.index l=x.index l

theorem Observed.relocate (a : Observed prior δ y i j trees) (done : Nat) :
    Observed prior δ (jump y done) i j trees := by
  obtain ⟨x,p,g⟩ := a.origin
  exact ⟨a.toPrimed.relocate done,a.answer,x,p,fun l h e=>g l h e⟩

theorem detect (wide : 128≤header t) (h : Landed prior δ x i j trees) :
    ∃ y,Runs D.sc D.u (probe t) x y (16*D.N*packet t D.u.n) ∧ Observed prior δ y i j trees := by
  have b := h.circuit.prepared.resident
  obtain ⟨y,r,g,jump⟩:=event D.sc wide h.toPrimed.panel b.banks.manifest
    (current prior δ i j) h.circuit.session.armed.ready.live (oriented prior δ i j)
    h.heap b.buffer h.circuit.prepared.matrix
  obtain ⟨z,l,f⟩ := h.origin
  refine ⟨y,r,g.primed wide h.toPrimed,jump,z,l,?_⟩
  intro k lb hi
  have := D.positive
  change orig.index 2+24*(64*D.u.n)≤k at lb
  unfold Job.N at hi
  exact (g.keep _ (by omega) (by unfold room physical;omega)).trans
    (f k lb (by unfold Job.N;omega))

#print axioms detect
end PortOrder
