import PortRefreshDue
import PortSeedPad

/-! Scalar width and cardinality are different. A raw name may be the
last physical address. The actual external ledger bounds simultaneous
senders to less than half of all labels; no dense-label condition. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortClip (Encounter Offered)
variable {ys : List Nat}
open PortSignedCap (Pack Placement BankSafe Advanced beforeContact contactTime)
open PortChart.Exit (Network Ports)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortTracked (body)
open PortController (step)
open ParityGuard (Closed)
variable {slots : Nat→Nat} {e : Nat×Nat} {δ : Lex P} {K : Nat}
open PortRecordScale (Source)
open PortRecordArena (Zone)
open PortRecordStart (senders)
open PortBill (lines)

def mouths (n : Nat) (a : Desk F P) (cap : Option (Lex P)) (row : Bool) :=
  labels (task n a cap) true row

def lanes (n : Nat) (a : Desk F P) (cap : Option (Lex P)) :=
  (mouths n a cap true).length+(mouths n a cap false).length

theorem Plan.mouths (h : Plan t u R x r a) (cap : Option (Lex P)) (row : Bool) :
    (mouths u.n a cap row).Pairwise (· < ·) ∧
    ∀ i∈mouths u.n a cap row,i<8*(8*u.n) := by
  unfold PortRefresh.mouths
  rw [←h.pin cap true row]
  exact ⟨PortClass.ordered _ _ _ _ _,fun i m=>
    Nat.lt_of_lt_of_le (PortClass.member.mp m).1 (by unfold physical;omega)⟩

theorem Plan.boundLanes (h : Plan t u R x r a)
    (g : Filled t u R x a cap trees) : lanes u.n a cap≤a.shelf.axes.length := by
  have e := g.send
  have len := e.count
  have len' : x.index 27+lanes u.n a cap=x.index 30 := by
    unfold lanes PortRefresh.mouths;rw [←Nat.add_assoc,e.mid,e.link,e.stop]
  have eq : (task u.n a cap).xs.length=a.shelf.axes.length := h.same.length_eq
  have le : (senders (task u.n a cap)).length≤(task u.n a cap).xs.length :=
    List.length_filter_le _ _
  omega

theorem sized (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (initial : (PortLedger.cuts z₀.start).length≤2*u.n) :
    f.desk.shelf.axes.length≤4*(8*u.n) := by
  have room := h.session.meter
  unfold PortFreshBank.Meter PortFreshPairs.quota lines at room
  rw [h.session.desk] at room
  have := h.prepared.loaded.space.legal
  omega

theorem notedSize (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (noted u archive)) :
    f.desk.shelf.axes.length≤4*(8*u.n) :=
  sized h (Nat.zero_le _)

theorem pendingSize (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (pending u archive)) :
    f.desk.shelf.axes.length≤4*(8*u.n) :=
  sized h (Nat.zero_le _)

#print axioms Plan.mouths
#print axioms Plan.boundLanes
#print axioms sized
#print axioms notedSize
#print axioms pendingSize

end PortRefresh
