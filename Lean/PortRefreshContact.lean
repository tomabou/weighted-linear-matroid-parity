import PortRefreshHandover
import PortSignedCapDrain

/-! No free clock or semantic state updater.  Under a closed forward
chart the real scan has a winner.  The signed branch is forced onto
contact, the timed log and all physical post-state prices agree. -/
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

theorem forced (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (plan : Plan t u R x r f.desk) (closed : Closed f.desk.s.g f.desk.shelf.M) :
    ∃ e,(FiveScan.run (task u.n f.desk none)).winner=some e := by
  obtain ⟨d,time,_,_,_⟩ := h.phase.pulse closed
  have timed : f.desk.orderedTime none (rows u.n f.desk) (cols u.n f.desk) sc=some d := by
    rw [Desk.order_eq h.phase.base.armed.ready.live.sparse plan.perm.1 plan.perm.2]
    exact time
  change (FiveScanFast.run (task u.n f.desk none)).1.time.map (ParityPrice.half sc)=some d at timed
  rw [(FiveScanFast.agree _).1,(FiveScan.verified _).1] at timed
  rw [(FiveScan.verified _).1]
  rcases (FiveScan.receipt (task u.n f.desk none) (FiveScan.order (task u.n f.desk none))).2
    with zero|⟨i,_,_,_,e,_⟩
  · rw [zero.2.2] at timed
    contradiction
  exact ⟨i,e⟩

theorem contactPC (machine : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret contact cut : Nat) (left right gap tail : Program)
    (pc : x.pc=PortNativePC.beginAt machine seed left)
    (h : Circuit machine.tab u R d S v s x r q xs archive sc A rs E f w z₀)
    (clear : Clear f) (wide : 128≤header machine.tab)
    (prices : Prices machine.tab u x f.desk) (words : Words u.n R x f.desk)
    (pack : Pack x w f.desk f.mark u.n R slots)
    (safe : BankSafe x w f.desk u.n R slots) (placed : Placement machine.tab u x R w slots)
    (closed : Closed f.desk.s.g f.desk.shelf.M)
    (won : (FiveScan.run (task u.n f.desk none)).winner=some e)
    (due : contactTime x=FiveScan.due (task u.n f.desk none) e) :
    let δ := period sc u.n f.desk e
    ∃ y n,Segment (step (body machine seed reject ret
      (PortSignedCap.motionBranch machine seed left contact cut right) gap tail) sc u) x y n ∧
      n≤507*physical u.n+116 ∧ y.pc=contact ∧ y.index 87=0 ∧
      Advanced machine.tab u x y R r w f.desk f.mark δ slots ∧
      Circuit machine.tab u R d S v s y r (q.tick δ) xs archive sc A rs E (f.shift δ)
        (w.tick f.desk f.mark δ) z₀ ∧
      Clear (f.shift δ) ∧ 0<δ ∧
      f.desk.timed (w.cap f.desk f.mark) sc=some δ ∧
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M := by
  intro δ
  have plan := initial h words prices
  obtain ⟨timed,pos,opened,pay⟩ := actualPeriod h plan closed won
  have eq : beforeContact x w f.desk f.mark=false := by
    simp [beforeContact,Books.capFree h.phase.forward,PortSignedCap.takeBefore]
  have date : if beforeContact x w f.desk f.mark then w.cap f.desk f.mark=some (δ+δ)
      else contactTime x=δ+δ := by rw [eq];exact due.trans pay
  have net := h.phase.base.escrow.toNetwork
  obtain ⟨y,n,s₀,b,dst,flag,out⟩ := PortSignedCap.motionPC (sc:=sc) machine seed reject ret
    contact cut left right gap tail pc plan wide pack safe placed net h.phase.base.ports date
  rw [eq] at dst flag
  have sub : f.desk.shelf.axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (plan.bound _ m)
  have size := ParityDefect.subset_bound plan.clear sub
  rw [List.length_range] at size
  have small := PortSignedCap.reduceFee net size
  have ready := (handover h wide placed out).shift closed timed pos
  exact ⟨y,n,s₀,by omega,dst,flag,out,ready,clear.shift δ,pos,timed,opened⟩

#print axioms forced
#print axioms contactPC

end PortRefresh
