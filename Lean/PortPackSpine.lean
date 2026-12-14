import PortPackEarly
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
theorem Done.grow (out : Done t u b S v s x r h L pairs resume y) :
    x.index (header t+1)≤y.index (header t+1) := by
  obtain ⟨z,g,m⟩:=out.returned.actual
  have low:=bounds t u
  have eq : z.index (header t+1)=x.index (header t+1) :=
    g.same _ (by omega) (.inl (by omega)) (.inl (by omega))
  exact Nat.le_trans (Nat.le_of_eq eq.symm) m.base

theorem stageBank (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (site : Site B.tab u s M A J x h)
    (win : Window B.tab u M A J x h.board.newGates)
    (prior : Strip B.tab u x L M J h) :
    ∃ y s₂ j, Runs sc u (make B) x y (bill B u.n h.board.newGates.length j L.length) ∧
      Armed B.tab u b S (log v s h j) s₂ y (replay r h.board.newGates) h L
        (book sched.record h.board.newGates.length) ∧ Still B.tab u x y A ∧ x.index (header B.tab+1)≤y.index (header B.tab+1) := by
  obtain ⟨z,w,s₂,j,exec,out,f,_,ready,p,pe,fr⟩:=
    PortCopyContact.run B ok sched input desk none empty site win
  have words:=importStrip site win prior out f
  have fit:=Ready.bound ready prior.order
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
  refine ⟨y,s₂,j,exec.seq next,⟨{ready with resident:=cur},order prior.order,raw,len,
    p,pe,by rw [fr,unused]⟩,⟨?_,?_,?_,vals.trans (f.val.trans out.guard.value)⟩,?_⟩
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

theorem runPinnedBank (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after pro pre)) more)
    (pc : x.pc=addr pre) (entry : Entry pro sc u x fuel (fun y=>Arrival B.tab u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new)) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      x.index (header B.tab+1)≤y.index (header B.tab+1) ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      n≤limit B fuel c deg u h v s s₂ j pairs := by
  obtain ⟨x₀,k,w,a,real,ptr⟩:=bridge link entry pc
  let x₁:=jump x₀ (addr (after pro pre))
  have got : Arrival B.tab u s A J x x₁ h:=real.move _
  have pin₁ : ptrs x₁ (physical u.n) J D h.board.new := ptr.move (fun _ _ _=>rfl)
  obtain ⟨L,g⟩:=got.strip
  obtain ⟨x₂,s₂,j,f,p,e,grow⟩:=stageBank B ok sched (got.prepared input) desk none empty unused got.site got.window g
  obtain ⟨l,run,cap⟩:=segment link f rfl
  obtain ⟨pairs,y,n,done,pass,bound⟩:=execute ok legal hc deg link (p.relocate _) rfl
  have pos:= List.length_pos_iff.mpr p.ok.nonempty
  have len:=done.returned.rows.length_eq
  rw [List.length_map] at len
  refine ⟨y,s₂,j,pairs,_,⟨⟨x₁,_,L,got,g.order,done,done.keep (e.relocate _)⟩,
    p.ok.okay,by omega⟩,⟨x₁,got,pin₁,done.keep (e.relocate _)⟩,
    Nat.le_trans got.frame.alloc (Nat.le_trans grow done.grow),
    PortController.join (PortController.join w run) pass,?_⟩
  rw [g.order.length_eq] at cap
  unfold limit
  omega

theorem paidPinnedBank (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after (leadingPass B.tab) pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates) (left : rows.Perm h.board.X)
    (right : cols.Perm h.board.Y) (data : Arrays B.tab u x rows cols)
    (pin : ptrs x (physical u.n) J D h.board.new) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      x.index (header B.tab+1)≤y.index (header B.tab+1) ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      slack u h+n≤cost (diff (spent u.n (finalBook u v s s₂ h j pairs)) (spent u.n v))
        (tariff B c deg u.n) := by
  obtain ⟨y,s₂,j,pairs,n,w,proof,growth,run,lim⟩:=runPinnedBank ok sched input desk none empty unused legal
    (B:=B) (c:=pivotPrice B.tab) (Nat.le_refl _) deg link pc
    (PortTwin.Seed.segmentPins ok sched input desk form free left right data pin)
  have prior : Certified u.m u.n v:=⟨⟨sched⟩,s,input.resident.old⟩
  have small:=fit ok sched input desk none empty legal
  have q:=w.pay B (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg prior small
  exact ⟨y,s₂,j,pairs,n,w,proof,growth,run,Nat.le_trans (Nat.add_le_add (Nat.le_refl _) lim) q⟩


#print axioms Done.grow
#print axioms stageBank
#print axioms runPinnedBank
#print axioms paidPinnedBank
end PortCopyWalk
