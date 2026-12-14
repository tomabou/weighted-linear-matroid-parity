import PortStripsColor
import PortShadowWorld
import PortOrderReceipt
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


structure State (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (q : Log F P)
    (xs : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F) (rs : List L)
    (E : List Nat) (f : Frontline F P) (w : Books P) (z₀ : Record) : Prop where
  circuit : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀
  shape : Surface t u R x r f.desk
  signed : PortShadow.Signed u.n R x f.desk w

def State.page (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) : Sample F P :=
  ⟨q,PortOrder.cap f.desk,PortRefresh.rows u.n f.desk,PortRefresh.cols u.n f.desk,
    by rw [h.circuit.session.desk];exact h.shape.panel.perm.1,
    by rw [h.circuit.session.desk];exact h.shape.panel.perm.2,
    by rw [h.circuit.session.desk];exact h.circuit.phase.base.armed.ready.live.sparse⟩

theorem State.axis (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) :
    UniqueIn h.page.shot.task.xs (List.range (physical u.n)) :=
  ⟨h.page.perm.nodup_iff.mpr h.page.sparse.1,
    fun _ m=>List.mem_range.mpr (h.circuit.prepared.loaded.stock.high _
      (h.page.perm.mem_iff.mp m))⟩

theorem State.instant (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (event : post f.desk≠none) :
    h.page.timed sc=some 0 := by
  rw [Sample.timed,Desk.order_eq h.page.sparse h.page.rows h.page.cols]
  have eq : h.page.cap=some 0 := by simp [page,PortOrder.cap,event]
  rw [eq]
  exact PortChart.Exit.Sweeper.zeroClock h.page.sparse sc

theorem State.deferred (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (quiet : post f.desk=none) :
    h.page.shot.task=task u.n f.desk none ∧
    h.page.timed sc=f.desk.timed (w.cap f.desk f.mark) sc := by
  have eq : h.page.cap=none := by simp [page,PortOrder.cap,quiet]
  have desk : h.page.s.desk=f.desk := h.circuit.session.desk
  constructor
  · change h.page.s.desk.ordered h.page.cap (PortRefresh.rows u.n f.desk)
      (PortRefresh.cols u.n f.desk)=_
    rw [eq,desk]
  have uncapped : w.cap f.desk f.mark=none := PortChart.Exit.Books.capFree h.circuit.phase.forward
  rw [Sample.timed,Desk.order_eq h.page.sparse h.page.rows h.page.cols,eq,uncapped,desk]

theorem quiet (live : a.LiveState sc) (silent : post a=none) : Closed a.s.g a.shelf.M := by
  have eq : a.meet=none ∧ a.discover=none := by
    change PortZero.links a.meet a.discover=none at silent
    cases e : a.meet <;> simp [e,PortZero.links] at silent ⊢
    exact silent
  exact live.closed eq.1 eq.2

theorem zeroBook (w : Books P) (f : Frontline F P) : w.tick f.desk f.mark 0=w := by
  have move (r : ParityGuard.Role) : ParityGuard.move r (0:Lex P) 0=0 := by
    cases r <;> simp only [ParityGuard.move,PortPriorityWitness.subNull,AddCommMonoid.add_zero]
  have eq (i) : PortChart.Exit.velocity f.desk f.mark (0:Lex P) i=0 := by
    unfold PortChart.Exit.velocity
    split
    · exact move _
    simp [move]
  simp only [Books.tick,eq,AddCommMonoid.add_zero]

#print axioms State.axis
#print axioms State.instant
#print axioms zeroBook
end PortStrips
