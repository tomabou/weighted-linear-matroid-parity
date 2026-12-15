import PortBitmapSite

/-!
A single physical transaction, including reconstruction of the actual
exchange order from in-place endpoint bitmaps. The executable site is
independent of matrix size, argument labels, the matching, and length.
Its only combinatorial premise is uniqueness on the indicated support.
The ledger and the scratch aperture are accounted for by the same
logical cardinality bound. The result includes the restored slot map.
-/
namespace PortBitmapTransaction
open Lean.Grind PortBill PortPrefix PortDispatchLedger
open PortPivotSeries (book)
open PortRankLedger (Billed)
open PortChart (Labels)
open PortPivot (Bid)
open PortRoute (Route)
open PortReplayRun (Result)
open PortTransaction (entry prefixPay)
open PortBitmapSite (Linked Active launch transfer)
open PortBitmap (order)
open PortStencilNext (addr)
open PortController (step join)
open StencilPivotQueue (Pairs)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {k c b deg q ret resume reject : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back anchor more : Program} {bill : Bill}

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat} {i : Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {post : Ctrl F P→Prop}

abbrev Plan (m n : Nat) (v : Book F P) (s : Store F)
    (rows cols : List Nat) (xs : Pairs) (q : Nat) :=
  PortPeelPlan.Plan m n v s (order (physical n) rows) (order (physical n) cols) xs q

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem prepare (legal : u.Legal)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume))) :
    ∃ xs q, Plan u.m u.n v s rows cols xs q := by
  have small : PeelArray.bound (physical u.n) (rows++cols) :=
    fun _ hi => List.mem_range.mp (input.live.2 hi)
  have r := (PortBitmap.pair input.live.1 small).1.length_eq
  exact PortPeelPlan.prepare legal.1 legal.2.1 schedule unused (by rw [r];exact space)
    ⟨PortBitmap.distinct input.live.1 small, fun _ hi => List.mem_range.mpr
      (PortBitmap.boundBoth _ _ _ _ hi)⟩ (PortBitmap.unique input.live.1 small input.unique)

theorem issue (legal : u.Legal) (hc : b+64+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    Route a ret front back sc u c deg v (book u.n v s xs) bill start post := by
  obtain ⟨y,j,run,lin,pre,active⟩ := launch legal sc site input
  have debit : j+i≤(b+64)*(physical u.n*width u.n) := by
    rw [Nat.add_mul,Nat.add_comm j i]
    exact Nat.add_le_add cap lin
  have paid := Nat.le_trans debit (prefixPay (b+64) deg (kernel a u.n) plan.legal mode work)
  have useRows : order (physical u.n) rows≠[] ∨
      bill=diff (tab u.n (book u.n v s xs)) (spent u.n v) := by
    exact work.imp_left (fun h => List.length_pos_iff.mp (by rw [←plan.length]
                                                             exact List.length_pos_iff.mpr h))
  have minimum : 64≤c := by omega
  exact PortPeelRoute.issue (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc plan site.solver active
    (join lead run) paid mode useRows
    (PortReplayRun.closing legal minimum plan.legal mode work site.replay
      (fun _ g => done _ (transfer pre g)))

theorem final (legal : u.Legal) (hc : b+64+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (done : ∀ xs q, Plan u.m u.n v s rows cols xs q →
      ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    ∃ w, Route a ret front back sc u c deg v w (diff (tab u.n w) (spent u.n v)) start post := by
  obtain ⟨pairs,probes,plan⟩ := prepare legal schedule unused space input
  exact ⟨_,issue legal hc plan site input lead cap (.inr rfl) (.inr rfl) (done pairs probes plan)⟩

theorem next {inside : Book F P → Ctrl F P → Prop}
    (legal : u.Legal) (hc : b+64+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (nonempty : rows≠[])
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (done : ∀ xs q, Plan u.m u.n v s rows cols xs q →
      ∀ y, Result a.tab u d L v s xs ctrl resume x y → inside (book u.n v s xs) y) :
    ∃ w, size v<size w ∧ Route a ret front back sc u c deg v w
      (diff (spent u.n w) (spent u.n v)) start (inside w) := by
  obtain ⟨pairs,probes,plan⟩ := prepare legal schedule unused space input
  have small : PeelArray.bound (physical u.n) (rows++cols) :=
    fun _ hi => List.mem_range.mp (input.live.2 hi)
  have r := (PortBitmap.pair input.live.1 small).1.length_eq
  have active : order (physical u.n) rows≠[] :=
    List.length_pos_iff.mp (by rw [r];exact List.length_pos_iff.mpr nonempty)
  have live : pairs≠[] :=
    List.length_pos_iff.mp (by rw [plan.length];exact List.length_pos_iff.mpr active)
  exact ⟨_,PortPeelRoute.progress plan active,
    issue legal hc plan site input lead cap (.inl rfl) (.inl live) (done pairs probes plan)⟩

theorem execute (legal : u.Legal) (hc : 64+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (sc : Scalars P) (deg : Nat) :
    ∃ xs q z l, Plan u.m u.n v s rows cols xs q ∧ Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) (pack ctrl x (addr (entry a anchor resume))) z l ∧
      l≤cost (diff (tab u.n (book u.n v s xs)) (spent u.n v))
        (PortResidual.tariff a c deg u.n) ∧ Result a.tab u d L v s xs ctrl resume x z := by
  obtain ⟨pairs,probes,plan⟩ := prepare legal schedule unused space input
  have call := issue (sc:=sc) (deg:=deg) (b:=0)
    (post:=Result a.tab u d L v s pairs ctrl resume x)
    (bill:=diff (tab u.n (book u.n v s pairs)) (spent u.n v)) legal hc
    plan site input (.stay _) (Nat.zero_le _) (.inr rfl) (.inr rfl) (fun _ h => h)
  obtain ⟨ok,_,z,l,run,lim,r⟩ :=
    call.realize (Nat.lt_of_lt_of_le legal.1 legal.2.1) (.inr rfl) (.inr rfl)
  exact ⟨pairs,probes,z,l,plan,ok,run,lim,r⟩

#print axioms prepare
#print axioms issue
#print axioms final
#print axioms next
#print axioms execute
end PortBitmapTransaction
