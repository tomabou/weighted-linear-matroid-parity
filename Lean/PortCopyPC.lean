import PortCopyStage
import PortChartGaugeArchived
/-! Install and run one fixed producer immediately before the actual
support extraction, peeling, pivot and positional replay sequence.
The producer may itself include a real matching/card prepass. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels Runs Cmd queueBase extent positions)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortCopyRoster (replay Window)
open PortCopyLedger (assign book)
open PortTwin (Site Built)
open PortRawPath (Resident Cut)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortGauge.Deck (Saved)

variable {w : Ctrl F P} {c deg : Nat}

open PortGauge.Reroll (control)
open PortGauge.Deck (key)
open PortCopyContact (Ready log)
open PortRoster.Roles (Wide)
open PortRoster (bounds regions)
open PeelArray (Block)
variable {L : List Nat}

open PortChart (addr)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortReplayAt (place)
open PortPrefix (tab)
open PortResidual (tariff)
open PortBill (cost)
open StencilPivotQueue (Pairs)
open PortPivotSeries (store)
open PortRoster.Picks (selected)
variable {B : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume : Nat} {front back pre more : Program} {pro : Cmd}
    {pairs : Pairs}


def after (pro : Cmd) (pre : Program) := pre++pro.emit (addr pre)

theorem addrAfter (pro : Cmd) (pre : Program) :
    addr (after pro pre)=addr pre+pro.size := by
  simp only [addr,after,List.length_append,Cmd.length,Nat.add_assoc]

theorem link (B : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) (pro : Cmd) :
    ∃ tail, Linked B ret front (PortRelease.back B ret front gap tail) reject resume
      (after pro (PortPeelSite.pre B ret front gap onset)) more := by
  let pre:=PortPeelSite.pre B ret front gap onset
  let code:=pro.emit (addr pre)
  have eq : PortPeelSite.pre B ret front gap (onset++code)=after pro pre := by
    simp only [PortPeelSite.pre,PortChart.commit,after,pre,code,List.append_assoc]
  obtain ⟨tail,g⟩:=PortRosterPath.link B ret front gap (onset++code) reject resume more
  rw [eq] at g
  exact ⟨tail,g⟩

theorem segment (link : Linked B ret front back reject resume (after pro pre) more)
    (p : Runs sc u pro x y j) (pc : x.pc=addr pre) :
    ∃ i,Segment (step (body B ret front back) sc u) x (jump y (addr (after pro pre))) i ∧ i≤j := by
  obtain ⟨post,w⟩:=link.site.installed
  have full : ∃ rest, body B ret front back=after pro pre ++ rest := by
    rw [w]
    simp only [place,PortRosterPath.start,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := full
  have len : (PortController.program pre).length=addr pre := by rw [PortChart.progEq,List.length_append];rfl
  obtain ⟨i,h,q⟩ := p (PortController.program pre) rest
  rw [len,show jump x (addr pre)=x from by rw [←pc];rfl,←addrAfter pro] at q
  refine ⟨i,?_,h⟩
  rw [step,pos,PortChart.progEq]
  rw [PortChart.progEq pre] at q
  simp only [after,List.append_assoc] at q ⊢
  exact q

#print axioms link
#print axioms segment
end PortCopyWalk
