import PortCopyResident
/-! Physical copy and roster staging from real contact. The extended
cut, matching condition, room, touched-card charge, and post-store
ledger all follow. No matching or layout oracle is passed to the code. -/
namespace PortCopyContact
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
open PortChart (Labels Runs Cmd)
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


abbrev log (v : Book F P) (s : Store F) (h : Harvest F P) (j : Nat) :=
  assign v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j

def cmd (B : Recipe .rect (2*l) (4*l+1)) := PortTwin.cmd B ;;ₚ PortCopyRoster.mark B.tab
def fee (B : Recipe .rect (2*l) (4*l+1)) (n d j : Nat) :=
  PortTwin.fee B n d j+PortCopyRoster.fee (physical n) d

structure Ready (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (h : Harvest F P)
    (z : Record) : Prop where
  resident : Resident t u b S h.board.src (h.board.beforeCols++h.board.T) v s x r
  installed : agrees (h.board.installed h.board.matching) (eval s) h.board.src
    (h.board.beforeCols++h.board.T)
  room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n
  cut : Cut u h.board.src (h.board.beforeCols++h.board.T) (h.board.X++h.board.C) (h.board.Y++h.board.T)
  only : ∃f,ParityNonzero.Only (eval s) (h.board.X++h.board.C) (h.board.Y++h.board.T) f
  workload : ((h.board.X++h.board.C)++(h.board.Y++h.board.T)).length≤names (lines u.m u.n) z
  okay : Certified u.m u.n v
  nonempty : h.board.X++h.board.C≠[]

theorem run (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (site : Site B.tab u s M A J x h)
    (win : Window B.tab u M A J x h.board.newGates) :
    ∃ y w s₂ j, Runs sc u (cmd B) x w (fee B u.n h.board.newGates.length j) ∧
      Built B.tab u s s₂ M A J x y h j ∧ PortRoster.Roles.Wide B.tab u y w ∧
      Saved B.tab u w (J+7*h.board.newGates.length) (J+7*h.board.newGates.length) ∧
      Ready B.tab u b S (log v s h j) s₂ w (replay r h.board.newGates) h
        (book sched.record h.board.newGates.length) ∧
      ∃ p : Schedule (lines u.m u.n) (physical u.n) (log v s h j).log,
        p.record=book sched.record h.board.newGates.length ∧ p.exchange=sched.exchange := by
  have m := input.matrix
  have fields:=input.resident
  have bound:=input.loaded.stock.high
  rw [desk] at m fields bound
  have old : Resident B.tab u b S h.board.beforeRows h.board.beforeCols v s x r :=
    {fields with all:=fields.all.reorder (PortTwin.axes h).1 (PortTwin.axes h).2}
  obtain ⟨y,s₂,j,run,out,installed⟩ := PortTwin.contactRun B ok site m
  obtain ⟨w,pass,safe,current,saved⟩:=PortCopyRoster.install sc old site win out (PortCopyRoster.apart ok)
  have scope:=PortCopyLedger.copies ok input desk none empty
  have paid:=PortCopyLedger.paid sched none scope input.resident.old out
  have room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n :=
    PortCopyRoster.room (fun i hi=>bound i (((PortTwin.axes h).1.append
      (PortTwin.axes h).2).mem_iff.mpr hi)) (PortCopyRoster.project site.deck)
  obtain ⟨cut,only⟩:=ok.installedCut room installed
  have seen := PortCopyLedger.workload ok input desk none empty
  have pos : h.board.X++h.board.C≠[]:=by
    have := List.length_pos_iff.mpr ok.exact.2.2.2.2.1
    apply List.length_pos_iff.mp
    rw [List.length_append];omega
  have len : h.board.newGates.length=h.board.new.length := by
    simp [Proposal.newGates,ParityConnect.reserved]
  rw [←len] at run
  exact ⟨y,w,s₂,j,run.seq pass,out,safe,saved,⟨current,installed,room,cut,only,seen,
    paid.2.1,pos⟩,paid.2.2⟩

theorem pay (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : PortTwin.minimum B≤c) (deg : Nat) (active : 0<h.board.newGates.length)
    (v : Book F P) (s : Store F) (j : Nat) :
    let d:=h.board.newGates.length
    fee B n d j+200*(d*physical n) ≤
      PortBill.cost (diff (spent n (log v s h j)) (spent n v))
        (PortFuel.prices n c deg (StencilRepeat.fee B (physical n))) := by
  intro d
  have w:=PortTwin.pay B hn hc deg (PortCopyLedger.invoice n v s
    (h.board.tags h.board.matching) h.board.matching h.board.newGates j) active
  have p:=PortCopyRoster.price hn active
  unfold log fee d
  omega

#print axioms run
#print axioms pay
end PortCopyContact
