import PortRefreshMotionPC
import PortClockPayload

/-! The selected branch returns with the old chart and full dynamic
directory intact. The circuit can now be shifted without a state oracle. -/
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

theorem handover (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t)
    (place : Placement t u x R w slots)
    (g : Advanced t u x y R r w f.desk f.mark δ slots) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have lo := PortRole.space h.arena wide
  have lim := PortScanArena.band u.n R
  have b := place.streamLow
  have c := place.streamHigh
  have e := place.pointerLow
  have a := place.pointerHigh
  let z := { y with value:=x.value }
  have stay : Protected t u R x z := by
    refine ⟨?_,fun _ _=>congrFun g.field _,fun _ _ _=>rfl,g.result⟩
    intro i l _ k
    exact g.fixed i ⟨by omega,by omega,by omega⟩ (by omega)
  have f₁ := h.keep stay (fun i l hi=>g.fixed i
    ⟨by unfold mark at *;omega,by unfold mark at *;omega,by unfold mark at *;omega⟩
    (by unfold mark at *;omega))
  exact keepPrices f₁ wide (fun _ _=>rfl) rfl rfl

def period (sc : Scalars P) (n : Nat) (a : Desk F P) (e : Nat×Nat) :=
  ParityPrice.half sc (FiveScan.due (task n a none) e)

theorem actualPeriod (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (plan : Plan t u R x r f.desk)
    (closed : Closed f.desk.s.g f.desk.shelf.M)
    (won : (FiveScan.run (task u.n f.desk none)).winner=some e) :
    let δ := period sc u.n f.desk e
    f.desk.timed (w.cap f.desk f.mark) sc=some δ ∧ 0<δ ∧
    ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M ∧
    FiveScan.due (task u.n f.desk none) e=δ+δ := by
  obtain ⟨d,time,pos,_,opened⟩ := h.phase.pulse closed
  have timed : f.desk.orderedTime none (rows u.n f.desk) (cols u.n f.desk) sc=some d := by
    rw [Desk.order_eq h.phase.base.armed.ready.live.sparse plan.perm.1 plan.perm.2]
    exact time
  change (FiveScanFast.run (task u.n f.desk none)).1.time.map (ParityPrice.half sc)=some d at timed
  rw [(FiveScanFast.agree _).1,PortClockShift.wonAt won] at timed
  have eq : d=period sc u.n f.desk e := (Option.some.inj timed).symm
  subst d
  rw [Books.capFree h.phase.forward]
  exact ⟨time,pos,opened,(ParityPrice.halves sc _).symm⟩

#print axioms handover
#print axioms actualPeriod

end PortRefresh
