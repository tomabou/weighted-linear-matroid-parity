import PortReplayRun

/-!
One concrete compound site: discover a matching, process its actual
ordered pivots, rotate and refresh the buffer as needed, replay the
surviving exchange words on the logical slot bank, and jump back.
The caller starts with active arrays and owns at most a linear setup
cost. It supplies the uniqueness theorem on the initial support, not an
execution order, physical output, or cost for any call past that point.
-/
namespace PortTransaction
open Lean.Grind PortBill PortPrefix PortDispatchLedger PortPeelRoute
open PortPivotSeries (book Legal)
open PortRankLedger (Billed)
open PortChart (Labels)
open PortPivot (Bid)
open PortRoute (Route)
open PortPeelPlan (Plan)
open PortReplayRun (Result)
open PortReplayAt (place)
open PortChart.Replay (cmd)
open PortFuel (prices)
open PortController (step)
open StencilPivotQueue (Pairs)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {k c b deg q ret resume reject : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back anchor more : Program} {bill : Bill}

def entry (a : Recipe .rect (2*k) (4*k+1)) (anchor : Program) (resume : Nat) :=
  place (cmd a.tab) anchor resume

structure Linked (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (anchor more : Program) : Prop where
  solver : Site a ret front back reject (PortChart.addr anchor) (entry a anchor resume) more
  replay : PortReplayAt.Installed (body a ret front back) (cmd a.tab) anchor resume

theorem link (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  obtain ⟨tail,solver,replay⟩ :=
    PortReplayAt.site a ret front gap onset reject resume (cmd a.tab) more
  exact ⟨tail,solver,replay⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat} {i : Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {post : Ctrl F P→Prop}

omit [DecidableEq P] in
theorem prefixPay (b deg R : Nat) (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v)) :
    b*(physical u.n*width u.n)≤cost bill (prices u.n b deg R) := by
  rw [PortFuel.scale]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<max 1 xs.length))
      (PortPeelSalary.amount R good mode work))

theorem issue (legal : u.Legal) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (entry a anchor resume))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (PortChart.addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : rows≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    Route a ret front back sc u c deg v (book u.n v s xs) bill start post := by
  have live : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v) :=
    work.imp_left (fun h => List.length_pos_iff.mp (by rw [plan.length];exact List.length_pos_iff.mpr h))
  have minimum : 64≤c := by
    unfold PortPeelSalary.minimum StencilPivotBuild.price at hc
    omega
  have paid := Nat.le_trans cap (prefixPay b deg (kernel a u.n) plan.legal mode live)
  exact PortPeelRoute.issue (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc plan site.solver input
    lead paid mode work (PortReplayRun.closing legal minimum plan.legal mode live site.replay done)

theorem final (legal : u.Legal) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (entry a anchor resume))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (PortChart.addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (done : ∀ xs q, Plan u.m u.n v s rows cols xs q →
      ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    ∃ w, Route a ret front back sc u c deg v w (diff (tab u.n w) (spent u.n v)) start post := by
  obtain ⟨pairs,probes,plan⟩ := PortPeelPlan.prepare legal.1 legal.2.1 schedule unused
    space input.live input.unique
  exact ⟨_,issue legal hc plan site input lead cap (.inr rfl) (.inr rfl) (done pairs probes plan)⟩

theorem next {inside : Book F P → Ctrl F P → Prop}
    (legal : u.Legal) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v)
    (unused : schedule.exchange.rows.length=0)
    (space : 2*rows.length≤PortLedger.names (lines u.m u.n) schedule.record)
    (nonempty : rows≠[])
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (entry a anchor resume))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (PortChart.addr (entry a anchor resume))) i)
    (cap : i≤b*(physical u.n*width u.n))
    (done : ∀ xs q, Plan u.m u.n v s rows cols xs q →
      ∀ y, Result a.tab u d L v s xs ctrl resume x y → inside (book u.n v s xs) y) :
    ∃ w, size v<size w ∧ Route a ret front back sc u c deg v w
      (diff (spent u.n w) (spent u.n v)) start (inside w) := by
  obtain ⟨pairs,probes,plan⟩ := PortPeelPlan.prepare legal.1 legal.2.1 schedule unused
    space input.live input.unique
  exact ⟨_,PortPeelRoute.progress plan nonempty,
    issue legal hc plan site input lead cap (.inl rfl) (.inl nonempty) (done pairs probes plan)⟩

#print axioms link
#print axioms issue
#print axioms final
#print axioms next
end PortTransaction
