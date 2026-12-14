import PortEpochSuffix
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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

open PortDispatchLedger (kernel)
open PortFuel (prices)
open PortBill (rent)
open FiveBound (width)
open PhaseMachine (Bill)
open PortPeelAttach (add raise)
variable {R K : Nat} {bs : Bill}

open PortTwin.Seed (Form Arrays)
open PortTwin (Vacant)
variable {rows cols : List Nat}


open PortGauge.Trim (ptrs)
variable {D : Nat}

open RollRoute (reserve)


structure OpenCut (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (h : Harvest F P)
    : Prop where
  resident : Resident t u b S h.board.src (h.board.beforeCols++h.board.T) v s x r
  installed : agrees (h.board.installed h.board.matching) (eval s) h.board.src
    (h.board.beforeCols++h.board.T)
  room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n
  cut : Cut u h.board.src (h.board.beforeCols++h.board.T) (h.board.X++h.board.C) (h.board.Y++h.board.T)
  only : ∃f,ParityNonzero.Only (eval s) (h.board.X++h.board.C) (h.board.Y++h.board.T) f
  nonempty : h.board.X++h.board.C≠[]

theorem openCutRun (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (input : Prepared B.tab u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (site : Site B.tab u s M A J x h)
    (win : Window B.tab u M A J x h.board.newGates) :
    ∃ y w s₂ j, Runs sc u (PortCopyContact.cmd B) x w (PortCopyContact.fee B u.n h.board.newGates.length j) ∧
      Built B.tab u s s₂ M A J x y h j ∧ PortRoster.Roles.Wide B.tab u y w ∧
      Saved B.tab u w (J+7*h.board.newGates.length) (J+7*h.board.newGates.length) ∧
      OpenCut B.tab u b S (log v s h j) s₂ w (replay r h.board.newGates) h := by
  have m := input.matrix
  have fields:=input.resident
  have bound:=input.loaded.stock.high
  rw [desk] at m fields bound
  have old : Resident B.tab u b S h.board.beforeRows h.board.beforeCols v s x r :=
    {fields with all:=fields.all.reorder (PortTwin.axes h).1 (PortTwin.axes h).2}
  obtain ⟨y,s₂,j,run,out,installed⟩ := PortTwin.contactRun B ok site m
  obtain ⟨w,pass,safe,current,saved⟩:=PortCopyRoster.install sc old site win out (PortCopyRoster.apart ok)
  have room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n :=
    PortCopyRoster.room (fun i hi=>bound i (((PortTwin.axes h).1.append
      (PortTwin.axes h).2).mem_iff.mpr hi)) (PortCopyRoster.project site.deck)
  obtain ⟨cut,only⟩:=ok.installedCut room installed
  have pos : h.board.X++h.board.C≠[]:=by
    have := List.length_pos_iff.mpr ok.exact.2.2.2.2.1
    apply List.length_pos_iff.mp
    rw [List.length_append];omega
  have len : h.board.newGates.length=h.board.new.length := by
    simp [Proposal.newGates,ParityConnect.reserved]
  rw [←len] at run
  exact ⟨y,w,s₂,j,run.seq pass,out,safe,saved,⟨current,installed,room,cut,only,pos⟩⟩


structure Launched (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (L : List Nat) : Prop where
  ok : OpenCut t u b S v s x r h
  walkAt : (walk h L).Perm ((h.board.X++h.board.C)++(h.board.Y++h.board.T))
  data : Block x.index (queueBase t u) (walk h L)
  len : x.index 22=(walk h L).length

theorem Launched.relocate (a : Launched t u b S v s x r h L) (pc : Nat) :
    Launched t u b S v s (jump x pc) r h L := by
  have p:=a.ok
  have c:=p.resident
  have m:=c.banks.manifest
  have keep : Wide t u x (jump x pc):=⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
  exact ⟨⟨⟨⟨keep.tracks c.banks.tracked,keep.manifest m,c.banks.room⟩,c.buffer,c.old,c.empty,
    keep.layout c.layout,c.data,c.all⟩,p.installed,p.room,p.cut,p.only,p.nonempty⟩,
    a.walkAt,a.data,a.len⟩


theorem OpenCut.bound (ready : OpenCut t u b S v s x r h) (a : L.Perm (h.board.X++h.board.Y)) :
    (walk h L).length≤physical u.n := by
  rw [(order a).length_eq]
  exact FiveRoundsWork.small ready.cut.live.1 (fun _ e=>List.mem_range.mp (ready.cut.live.2 e))

theorem stageEpoch (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (input : Prepared B.tab u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (site : Site B.tab u s M A J x h)
    (win : Window B.tab u M A J x h.board.newGates)
    (prior : Strip B.tab u x L M J h) :
    ∃ y s₂ j, Runs sc u (make B) x y (bill B u.n h.board.newGates.length j L.length) ∧
      Launched B.tab u b S (log v s h j) s₂ y (replay r h.board.newGates) h L ∧ Still B.tab u x y A ∧ x.index (header B.tab+1)≤y.index (header B.tab+1) := by
  obtain ⟨z,w,s₂,j,exec,out,f,_,ready⟩:=
    openCutRun B ok input desk site win
  have words:=importStrip site win prior out f
  have fit:=OpenCut.bound ready prior.order
  obtain ⟨y,next,cur,len,raw,keep,field,vals⟩ := run sc words ready.resident fit
  have b₁:=bounds B.tab u
  have b₂:=(regions B.tab u).terminal
  have b₃:=(regions B.tab u).manifest
  have b₄:=(regions B.tab u).flags
  have b₅:=(regions B.tab u).labels
  have b₆:=(regions B.tab u).bitmap
  have offset : key B.tab u.n+2=PortChart.archive B.tab u.n:=b₂
  have m:=site.gap.hi
  have space:=win.high
  have high:=Nat.le_trans site.gap.top out.guard.alloc
  unfold physical at fit
  refine ⟨y,s₂,j,exec.seq next,⟨{ready with resident:=cur},order prior.order,raw,len⟩,⟨?_,?_,?_,vals.trans (f.val.trans out.guard.value)⟩,?_⟩
  · rw [keep _ (by omega) (.inl (by omega)),f.keep _ (by omega) (.inl (by omega))]
    exact high
  · intro i lo hi
    unfold physical at lo
    change (L++extra h.board.newGates).length≤_ at fit
    exact (keep i (by omega) (.inr (by omega))).trans
      ((f.keep _ (by omega) (.inr (by omega))).trans
        (out.guard.keep _ (by omega) hi (.inr (by omega))))
  · intro i a h
    rw [field,f.field]
    exact out.guard.field i a h
  rw [keep _ (by omega) (.inl (by omega)),f.keep _ (by omega) (.inl (by omega))]
  exact out.guard.alloc


#print axioms openCutRun
#print axioms stageEpoch
end PortCopyWalk

