import PortEpochStage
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

open PortEpoch (Account)
structure EpochDone (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (L : List Nat) (pairs : Pairs) (resume : Nat) (y : Ctrl F P) : Prop where
  returned : Returned t u b S h.board.src (h.board.beforeCols++h.board.T) v s x
    (selected r (walk h L)) (h.board.X++h.board.C) (h.board.Y++h.board.T) pairs resume y
  spool : Spool t u y pairs
  growth : size (updated u v s pairs)=size v+(h.board.X++h.board.C).length
  extension : Extends v (updated u v s pairs)
  valid : Account u.n (updated u v s pairs)
  congruent : agrees (pad h.board.rows h.board.cols h.board.pivot)
    (view (pivotPositions h.board pairs) (eval (store u.n s pairs)))
    (rack h.board).rows (rack h.board).cols
  distinct : Disjoint (pivotPositions h.board pairs)
  small : ∀ i∈(rack h.board).axes,slot (pivotPositions h.board pairs) i<physical u.n

theorem EpochDone.keep (out : EpochDone t u b S v s x r h L pairs resume y)
    (f : Still t u start x A) : Still t u start y A := by
  have ret:=out.returned
  obtain ⟨z,g,m⟩:=ret.actual
  have low:=bounds t u
  have eq : z.index (header t+1)=x.index (header t+1) :=
    g.same _ (by omega) (.inl (by omega)) (.inl (by omega))
  have shift:A≤z.index (header t+1):=by rw [eq];exact f.alloc
  exact ⟨Nat.le_trans shift m.base,
    fun i l e=>(ret.fixed i l (Nat.lt_of_lt_of_le e f.alloc)).trans (f.keep i l e),
    fun i l e=>(ret.field i l (Nat.lt_of_lt_of_le e f.alloc)).trans (f.field i l e),
    ret.values.trans f.value⟩

theorem executeFresh (ok : h.Contact sc u) (legal : u.Legal)
    (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume pre more)
    (a : Launched B.tab u b S (log v s h j) s₂ x r h L)
    (ap : Aperture u h) (room : Headroom u v h)
    (prev : Account u.n v) (pc : x.pc=addr pre) :
    Account u.n (log v s h j) ∧
    ∃ pairs y j₁,EpochDone B.tab u b S (log v s h j) s₂ x r h L pairs resume y ∧
      Segment (step (body B ret front back) sc u) x y j₁ ∧
      j₁≤cost (diff (spent u.n (updated u (log v s h j) s₂ pairs)) (spent u.n (log v s h j))) (tariff B c deg u.n) := by
  obtain ⟨f,only⟩:=a.ok.only
  obtain ⟨pairs,y,j₁,out,keep,len,run,pay⟩:=PortRawPath.executeEpoch legal hc link
    a.ok.resident a.ok.cut ap.main only a.walkAt a.data a.len pc sc deg
    false (.inl a.ok.nonempty)
  obtain ⟨e,i,jj⟩:=ok.postReplay a.ok.room a.ok.installed out
  have len₂:=out.rows.length_eq
  rw [List.length_map] at len₂
  obtain ⟨alive,cert,_⟩:=countsChronological prev.counts room a.ok.resident.old out.legal len₂
  exact ⟨alive,pairs,y,j₁,⟨out,keep,len,(PortPivotSeries.extension _ _ out.legal).1,cert,e,i,jj⟩,run,pay⟩


theorem EpochDone.grow (out : EpochDone t u b S v s x r h L pairs resume y) :
    x.index (header t+1)≤y.index (header t+1) := by
  obtain ⟨z,g,m⟩:=out.returned.actual
  have low:=bounds t u
  have eq : z.index (header t+1)=x.index (header t+1) :=
    g.same _ (by omega) (.inl (by omega)) (.inl (by omega))
  exact Nat.le_trans (Nat.le_of_eq eq.symm) m.base


structure EpochComplete (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (A J : Nat) (s₂ : Store F) (j : Nat)
    (pairs : Pairs) (resume : Nat) (y : Ctrl F P) : Prop where
  core : ∃ x₁ x₂ L, Arrival t u s A J x x₁ h ∧
    L.Perm (h.board.X++h.board.Y) ∧
    EpochDone t u b S (log v s h j) s₂ x₂ (replay r h.board.newGates) h L pairs resume y ∧
    Still t u x₁ y A
  interim : Account u.n (log v s h j)
  active : 0<pairs.length


theorem runRepeated (ok : h.Contact sc u)
    (ap : Aperture u h) (room : Headroom u v h) (prev : Account u.n v)
    (input : Prepared B.tab u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (legal : u.Legal) (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after pro pre)) more)
    (pc : x.pc=addr pre) (entry : Entry pro sc u x fuel (fun y=>Arrival B.tab u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new)) :
    ∃ y s₂ j pairs n,EpochComplete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      x.index (header B.tab+1)≤y.index (header B.tab+1) ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      n≤limit B fuel c deg u h v s s₂ j pairs := by
  obtain ⟨x₀,k,w,a,real,ptr⟩:=bridge link entry pc
  let x₁:=jump x₀ (addr (after pro pre))
  have got : Arrival B.tab u s A J x x₁ h:=real.move _
  have pin₁ : ptrs x₁ (physical u.n) J D h.board.new := ptr.move (fun _ _ _=>rfl)
  obtain ⟨L,g⟩:=got.strip
  obtain ⟨x₂,s₂,j,f,p,e,grow⟩:=stageEpoch B ok (got.prepared input) desk got.site got.window g
  obtain ⟨l,run,cap⟩:=segment link f rfl
  obtain ⟨alive,pairs,y,n,done,pass,bound⟩:=executeFresh ok legal hc deg link (p.relocate _) ap room prev rfl
  have pos:= List.length_pos_iff.mpr p.ok.nonempty
  have len:=done.returned.rows.length_eq
  rw [List.length_map] at len
  refine ⟨y,s₂,j,pairs,_,⟨⟨x₁,_,L,got,g.order,done,done.keep (e.relocate _)⟩,
    alive,by omega⟩,⟨x₁,got,pin₁,done.keep (e.relocate _)⟩,
    Nat.le_trans got.frame.alloc (Nat.le_trans grow done.grow),
    PortController.join (PortController.join w run) pass,?_⟩
  rw [g.order.length_eq] at cap
  unfold limit
  omega


theorem EpochComplete.pay (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<u.n)
    (hc : minimum B≤c) (deg : Nat)
    (old : Account u.n v)
    (small : (h.board.X++h.board.Y).length+2*h.board.newGates.length≤physical u.n)
    (q : EpochComplete B.tab u b S v s x r h A J s₂ j pairs resume y) :
    slack u h + limit B (seedFee B.tab u h) (pivotPrice B.tab) deg u h v s s₂ j pairs ≤
      cost (diff (spent u.n (updated u (log v s h j) s₂ pairs)) (spent u.n v)) (tariff B c deg u.n) := by
  obtain ⟨_,_,_,_,_,p,_⟩:=q.core
  let mid:=log v s h j
  let last:=updated u mid s₂ pairs
  let debit := diff (spent u.n last) (spent u.n mid)
  have ext : Extends v mid :=
    (PortCopyLedger.changes v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j).1
  have combine := PortCue.costCarry (spent u.n v) (spent u.n mid)
    (spent u.n last) (tariff B c deg u.n) (Account.progress hn old q.interim ext).1
    (Account.progress hn q.interim p.valid p.extension).1
  have paid := retain B hn hc deg (d:=h.board.newGates.length) (j:=j)
    (bs:=diff (spent u.n mid) (spent u.n v))
    (PortCopyLedger.invoice u.n v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j)
  have room := covered B hc u.n deg debit
  have a : PortRankLedger.Billed u.n mid (PortPivotSeries.book u.n mid s₂ pairs) debit :=
    .inl rfl
  have enough := PortPeelSalary.amount (kernel B u.n) p.returned.legal a
    (.inl (List.length_pos_iff.mp q.active))
  rw [Nat.max_eq_right q.active] at enough
  have major:=Nat.mul_le_mul_left (spare B.tab) enough
  have seen:=p.returned.rows.length_eq
  rw [List.length_map,List.length_append] at seen
  have low : h.board.X.length≤physical u.n:=by rw [List.length_append] at small;omega
  have fixed:=chargeFixed B.tab hn q.active (by omega : h.board.X.length≤pairs.length) low small
  dsimp only [debit,last,mid] at major room combine paid
  unfold slack limit seedFee bill
  omega


theorem EpochComplete.progress (a : EpochComplete t u b S v s x r h A J s₂ j pairs resume y) :
    let f:=finalBook u v s s₂ h j pairs
    size v<size f ∧ Account u.n f ∧ Extends v f := by
  intro f
  obtain ⟨x₁,x₂,L,got,_,done,_⟩:=a.core
  have ext : Extends v (log v s h j) ∧ size (log v s h j)=size v+2*h.board.newGates.length :=
    PortCopyLedger.changes v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j
  have pos:=a.active
  have inc : size f=size (log v s h j)+pairs.length :=
    (PortPivotSeries.extension _ _ done.returned.legal).2
  have fst:=ext.1
  have snd:=done.extension
  refine ⟨by omega,done.valid,fst.same.trans snd.same,?_,?_,?_,?_⟩
  · exact fst.edits.trans snd.edits
  · exact fst.reads.trans snd.reads
  · exact fst.outer.trans snd.outer
  exact fst.inner.trans snd.inner


#print axioms runRepeated
#print axioms EpochComplete.pay
#print axioms EpochComplete.progress
end PortCopyWalk

