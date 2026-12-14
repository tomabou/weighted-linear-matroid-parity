import BoardChronicleUnary
import PortCueClaims
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}

open FiveStore (Mat Store Op)
open PortPulseRetire (retired ops)
open PortClip (action released)
open PortCue (sweptBook opcode)
open Sweeper (deck order)
open FiveRoundsWork (Batch Visits)
open FiveBill (touches)
variable {es fs : List (Op F)} {ds : List Nat} {bs : List Batch} {N M J n k₀ : Nat}
  {owner : Nat→Nat} {old cur : Store F}

open Sweeper (Cue Match Realized)
open FiveStore (eval dense width)
open ForestLine (Touch)
open ParityProjection (perform turn)
open PortOwnership (Owned)
variable {a:Desk F P} {target donor root:Nat}

open PortPivotBook (held)
open Desk (Response)
variable {cmd:Response} {token : Cue}




open PortCue (ActiveClaims)
open FiveStoreLayout (record)
open Sweeper (Present)
open Sweeper.Evict (Stable)
variable {Q : FiveStoreLayout.Book}

theorem spot (h:Station sc u s w) (m:target∈s.desk.shelf.axes)
    (actor:owns s.desk s.mark target donor)
    (oldP:Present s.desk old)
    (run:FiveStore.step old ((send s.desk donor root target).code F)=some cur)
    (oldC:ActiveClaims s.desk s.mark Q) :
    Present s.desk cur ∧ ActiveClaims s.desk s.mark
      (record Q ((send s.desk donor root target).code F)) := by
  obtain ⟨owner,tag,_⟩:=h.escrow.marks _ _ actor.2
  refine ⟨PortOwnership.Owned.grafted oldP (fun _ mi=>by rw [List.mem_singleton.mp mi];exact m) run,?_⟩
  exact oldC.add (F:=F) ⟨s.desk.s.g.pos donor,root,donor,[target]⟩
    ⟨owner,by change s.mark (s.desk.s.g.block donor)=some donor;rw [tag];exact actor.2⟩
    (fun _ mi=>by rw [List.mem_singleton.mp mi];exact ⟨m,actor⟩)

theorem spotUnary (h:Station sc u s w)
    (ok:s.desk.Admissible sc c cmd) (route:s.desk.route s.mark c=cmd) (un:cmd≠.fuse)
    (oldP:Present s.desk old) (run:FiveStore.step old ((cue s.desk cmd).code F)=some cur)
    (oldC:ActiveClaims s.desk s.mark Q) (t b:Nat) :
    Present (cmd.apply s.desk c t b) cur ∧
      ActiveClaims (cmd.apply s.desk c t b) (cmd.next s.desk c b s.mark)
      (record Q ((cue s.desk cmd).code F)) := by
  have live:=h.armed.ready.live
  cases ok with
  | fuse => exact False.elim (un rfl)
  | swing t' _ _ =>
    have key:=Desk.swingRead route
    obtain ⟨a₁,a₂⟩:=spot h (live.bound _ t'.marked.1)
      ⟨t'.different,(congrArg _ t'.marked.2).trans key⟩ oldP run oldC
    exact ⟨a₁,⟨a₂.rows,a₂.cols⟩⟩
  | scrub p _ =>
    have key:=scrubMark h p route
    obtain ⟨a₁,a₂⟩:=spot h (live.live p.plus)
      ⟨fun eq=>(live.book.parent _ _ p.plus p.parent).2.2.1 ((congrArg _ eq).symm.trans p.plus),key⟩
      oldP run oldC
    exact ⟨a₁,⟨a₂.rows,a₂.cols⟩⟩

#print axioms spot
#print axioms spotUnary
end PortChart.Exit.Chronicle
