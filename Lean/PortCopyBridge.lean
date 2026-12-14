import PortCopyExecute
import PortSeedPC
/-! Embed the physical old-rectangle producer in the same program
before installing the new reversed dummy coordinates and executing
the unique matching pivots. -/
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

open PortChart.Exit (rack pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (Disjoint slot)
open ParityPeelMixed (pad)
open PortRosterTransaction (charge)
open PortReplayRun (Spool)
open StencilPort (header)
open PortRawPath (Returned executeTracked)
variable {start : Ctrl F P}

open PortTwin.Seed (Arrival leadingPass)
open PortCopyLedger (book)
variable {Z : Ctrl F P} {fuel : Nat}


/-- Signature satisfied by `PortTwin.Seed.segment` for its real
old-support peeling program, not an oracle for pairs. -/
def Entry (pro : Cmd) (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (fuel : Nat) (Q : Ctrl F P→Prop) : Prop :=
  ∀ p back : Program, ∃ y j,
    Segment (ParityCode.code (p++pro.emit p.length++back) sc u)
      (jump x p.length) (jump y (p.length+pro.size)) j ∧ j≤fuel ∧ Q y

theorem bridge {Q : Ctrl F P→Prop}
    (link : Linked B ret front back reject resume (after (make B) (after pro pre)) more)
    (start : Entry pro sc u x fuel Q) (pc : x.pc=addr pre) :
    ∃ y j, Segment (step (body B ret front back) sc u) x (jump y (addr (after pro pre))) j ∧
      j≤fuel ∧ Q y := by
  obtain ⟨post,w⟩:=link.site.installed
  have full : ∃ rest, body B ret front back=after pro pre ++ rest := by
    rw [w]
    simp only [place,PortRosterPath.start,after,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := full
  have len : (PortController.program pre).length=addr pre := by rw [PortChart.progEq,List.length_append];rfl
  obtain ⟨y,i,q,h,result⟩:=start (PortController.program pre) rest
  rw [len,show jump x (addr pre)=x from by rw [←pc];rfl,←addrAfter pro] at q
  refine ⟨y,i,?_,h,result⟩
  rw [step,pos,PortChart.progEq]
  rw [PortChart.progEq pre] at q
  simp only [after,List.append_assoc] at q ⊢
  exact q

theorem combined (pro : Cmd) (B : Recipe .rect (2*l) (4*l+1)) (pre : Program) :
    after (pro ;;ₚ make B) pre = after (make B) (after pro pre) := by
  change pre ++ (pro.emit (addr pre) ++ (make B).emit (addr pre+pro.size))=
    after pro pre ++ (make B).emit (addr (after pro pre))
  rw [addrAfter]
  simp only [after,List.append_assoc]

theorem site (B : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) (pro : Cmd) :
    ∃ tail, Linked B ret front (PortRelease.back B ret front gap tail) reject resume
      (after (make B) (after pro (PortPeelSite.pre B ret front gap onset))) more := by
  rw [←combined]
  exact link B ret front gap onset reject resume more _

theorem Still.relocate (p : Still t u x y A) (pc : Nat) :
    Still t u x (jump y pc) A := ⟨p.alloc,p.keep,p.field,p.value⟩

structure Complete (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (A J : Nat) (s₂ : Store F) (j : Nat)
    (pairs : Pairs) (resume : Nat) (y : Ctrl F P) : Prop where
  core : ∃ x₁ x₂ L, Arrival t u s A J x x₁ h ∧
    L.Perm (h.board.X++h.board.Y) ∧
    Done t u b S (log v s h j) s₂ x₂ (replay r h.board.newGates) h L pairs resume y ∧
    Still t u x₁ y A
  interim : Certified u.m u.n (log v s h j)
  active : 0<pairs.length

def limit (B : Recipe .rect (2*l) (4*l+1)) (fuel c deg : Nat)
    (u : Input F P) (h : Harvest F P) (v : Book F P) (s s₂ : Store F)
    (j : Nat) (pairs : Pairs) :=
  fuel+bill B u.n h.board.newGates.length j (h.board.X++h.board.Y).length+
    cost (diff (spent u.n (updated u (log v s h j) s₂ pairs)) (spent u.n (log v s h j)))
      (tariff B c deg u.n)

theorem runWith (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after pro pre)) more)
    (pc : x.pc=addr pre) (entry : Entry pro sc u x fuel (fun y=>Arrival B.tab u s A J x y h)) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      n≤limit B fuel c deg u h v s s₂ j pairs := by
  obtain ⟨x₀,k,w,a,real⟩:=bridge link entry pc
  let x₁:=jump x₀ (addr (after pro pre))
  have got : Arrival B.tab u s A J x x₁ h:=real.move _
  obtain ⟨L,g⟩:=got.strip
  obtain ⟨x₂,s₂,j,f,p,e⟩:=stage B ok sched (got.prepared input) desk none empty unused got.site got.window g
  obtain ⟨l,run,cap⟩:=segment link f rfl
  obtain ⟨pairs,y,n,done,pass,bound⟩:=execute ok legal hc deg link (p.relocate _) rfl
  have pos:= List.length_pos_iff.mpr p.ok.nonempty
  have len:=done.returned.rows.length_eq
  rw [List.length_map] at len
  refine ⟨y,s₂,j,pairs,_,⟨⟨x₁,_,L,got,g.order,done,done.keep (e.relocate _)⟩,
    p.ok.okay,by omega⟩,PortController.join (PortController.join w run) pass,?_⟩
  rw [g.order.length_eq] at cap
  unfold limit
  omega

#print axioms site
#print axioms runWith
end PortCopyWalk
