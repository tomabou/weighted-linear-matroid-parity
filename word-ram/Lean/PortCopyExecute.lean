import PortCopyPC
/-! Consume the actual extended support, including the two new slot
lists. The unique physical pivot sequence and simultaneous ambient
dictionary are proved from the contact, and the replay spool remains
available for subsequent reindexing. -/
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


abbrev updated (u : Input F P) (v : Book F P) (s : Store F) (pairs : Pairs) :=
  PortPivotSeries.book u.n v s pairs

structure Done (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (L : List Nat) (pairs : Pairs) (resume : Nat) (y : Ctrl F P) : Prop where
  returned : Returned t u b S h.board.src (h.board.beforeCols++h.board.T) v s x
    (selected r (walk h L)) (h.board.X++h.board.C) (h.board.Y++h.board.T) pairs resume y
  spool : Spool t u y pairs
  growth : size (updated u v s pairs)=size v+(h.board.X++h.board.C).length
  extension : Extends v (updated u v s pairs)
  valid : Certified u.m u.n (updated u v s pairs)
  congruent : agrees (pad h.board.rows h.board.cols h.board.pivot)
    (view (pivotPositions h.board pairs) (eval (store u.n s pairs)))
    (rack h.board).rows (rack h.board).cols
  distinct : Disjoint (pivotPositions h.board pairs)
  small : ∀ i∈(rack h.board).axes,slot (pivotPositions h.board pairs) i<physical u.n

theorem Done.keep (out : Done t u b S v s x r h L pairs resume y)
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

theorem execute (ok : h.Contact sc u) (legal : u.Legal)
    (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume pre more)
    (a : Armed B.tab u b S v s x r h L z) (pc : x.pc=addr pre) :
    ∃ pairs y j,Done B.tab u b S v s x r h L pairs resume y ∧
      Segment (step (body B ret front back) sc u) x y j ∧
      j≤cost (diff (spent u.n (updated u v s pairs)) (spent u.n v)) (tariff B c deg u.n) := by
  obtain ⟨sched,eq,clear⟩:=a.fresh
  obtain ⟨f,only⟩:=a.ok.only
  obtain ⟨pairs,y,j,out,keep,len,cert,run,pay⟩:=executeTracked legal hc sched clear link
    a.ok.resident a.ok.cut (by rw [eq];exact a.ok.workload) only a.walkAt a.data a.len pc sc deg
    false (.inl a.ok.nonempty)
  obtain ⟨e,i,jj⟩:=ok.postReplay a.ok.room a.ok.installed out
  exact ⟨pairs,y,j,⟨out,keep,len,(PortPivotSeries.extension _ _ out.legal).1,cert,e,i,jj⟩,run,pay⟩

#print axioms Done.keep
#print axioms execute
end PortCopyWalk
