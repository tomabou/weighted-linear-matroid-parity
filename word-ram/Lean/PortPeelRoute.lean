import PortPeelAttach
import PortPeelSite
import PortPeelLead

/-!
Discharge the peeling premise in PortPeelAttach with the concrete program.
One final or in-phase route can now start with only the two active label
arrays. Neither the matching nor its order is provided to the machine.
The continuation receives the surviving data needed to replay the exact
exchanges on the slot map. A late cardinality bound suffices for fresh
tickets even if the physical labels are large or were reused.
-/
namespace PortPeelRoute
open Lean.Grind PortPrefix PortBill PortDispatchLedger PortBatchArchive PortPeelAttach
open PortPivotBook (held)
open PortPivotSeries (book)
open PortRankLedger (Billed)
open PortChart (Labels queueBase)
open PortPivot (Bid)
open PortRoute (Route)
open PortPeelPlan (Plan)
open PortStencilNext (addr)
open PortFuel (prices)
open PortController (step)
open StencilPivotQueue (Pairs)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {k c b deg q : Nat} {bill : Bill}
    {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {a : Recipe .rect (2*k) (4*k+1)}
    {reject ret done i : Nat} {front back more pre : Program} {post : Ctrl F P→Prop}

def Site (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (reject done : Nat) (pre more : Program) :=
  body a ret front back=PortPivotLoop.body a reject done (PortPeelLead.front a.tab pre) more

structure Active (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (d : Bid) (L : Labels)
    (v : Book F P) (s : Store F) (rows cols : List Nat) (f : Nat → Nat)
    (ctrl : Ctrl F P) (x : Tape F) (pre : Program) : Prop where
  banks : Banks a.tab u d L (pack ctrl x (addr pre))
  buffer : Buffer a.tab s (physical u.n) (width u.n) (directory a.tab u.n) x
  data : PortPeelABI.Input a.tab (physical u.n) (directory a.tab u.n) (queueBase a.tab u)
      rows cols x
  held : PortPivotBook.held u.n v s
  live : PortLedger.UniqueIn (rows++cols) (List.range (physical u.n))
  unique : ParityNonzero.Only (eval s) rows cols f

theorem issue (hn : 0<u.n) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q) (site : Site a ret front back reject done pre more)
    (input : Active a u d L v s rows cols f ctrl x pre)
    (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr pre)) i)
    (cap : i≤cost bill (prices u.n b deg (kernel a u.n)))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : rows≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (finish : Closing a ret front back sc u d L v s xs ctrl done x c deg bill post) :
    Route a ret front back sc u c deg v (book u.n v s xs) bill start post :=
  attach hn hc plan site lead cap input.banks input.held mode work
    (PortPeelLead.run a reject done sc u ctrl pre more input.buffer input.data plan.slots
      input.live.1 input.unique (fun _ hi => List.mem_range.mp (input.live.2 hi)) plan.answer)
    finish

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem progress (plan : Plan u.m u.n v s rows cols xs q) (live : rows≠[]) :
    size v<size (book u.n v s xs) := by
  have eq := (PortPivotSeries.extension u.n v plan.legal).2
  rw [eq,plan.length]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr live)

theorem final (legal : u.Legal) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (site : Site a ret front back reject done pre more)
    (input : Active a u d L v s rows cols f ctrl x pre)
    (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr pre)) i)
    (prepare : ∀ pairs probes, Plan u.m u.n v s rows cols pairs probes →
      let due := diff (tab u.n (book u.n v s pairs)) (spent u.n v)
      i≤cost due (prices u.n b deg (kernel a u.n)) ∧
      Closing a ret front back sc u d L v s pairs ctrl done x c deg due post) :
    ∃ w, Route a ret front back sc u c deg v w (diff (tab u.n w) (spent u.n v)) start post := by
  obtain ⟨pairs,probes,plan⟩ := PortPeelPlan.prepare legal.1 legal.2.1 schedule unused
    space input.live input.unique
  obtain ⟨cap,finish⟩ := prepare pairs probes plan
  exact ⟨_,issue (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc plan site input lead cap
    (.inr rfl) (.inr rfl) finish⟩

#print axioms issue
#print axioms progress
#print axioms final
end PortPeelRoute
