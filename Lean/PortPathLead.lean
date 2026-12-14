import PortBitmapTransaction

/-! Price a *list* of slot writes against its actual increments in the
rank ledger. The total debit includes the empty closing call. -/
namespace PortPathLead
open Lean.Grind PortBill PortPrefix PortDispatchLedger
open PortPivotSeries (book)
open PortRankLedger (Billed)
open PortChart (Labels)
open PortPivot (Bid)
open PortRoute (Route)
open PortReplayRun (Result)
open PortTransaction (entry)
open PortBitmapTransaction (Plan)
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

theorem issue (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤708*(max 1 xs.length*(physical u.n*width u.n)))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    Route a ret front back sc u c deg v (book u.n v s xs) bill start post := by
  obtain ⟨y,j,run,lin,pre,active⟩ := launch legal sc site input
  have debit : j+i≤772*(max 1 xs.length*(physical u.n*width u.n)) := by
    have e : physical u.n*width u.n ≤ max 1 xs.length*(physical u.n*width u.n) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have paid : j+i≤PortBill.cost bill (PortFuel.prices u.n 772 deg (kernel a u.n)) := by
    rw [PortFuel.scale]
    exact Nat.le_trans debit (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
      (PortPeelSalary.amount _ plan.legal mode work))
  have useRows : order (physical u.n) rows≠[] ∨
      bill=diff (tab u.n (book u.n v s xs)) (spent u.n v) := by
    exact work.imp_left (fun h => List.length_pos_iff.mp (by rw [←plan.length]
                                                             exact List.length_pos_iff.mpr h))
  have minimum : 64≤c := by omega
  exact PortPeelRoute.issue (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc plan site.solver active
    (join lead run) paid mode useRows
    (PortReplayRun.closing legal minimum plan.legal mode work site.replay
      (fun _ g => done _ (transfer pre g)))


theorem cap {i j L N r : Nat} (u : i≤(L+2)*(129*N)) (v : j≤192*N)
    (length : L=2*r) : j+i≤708*(max 1 r*N) := by
  have w : (L+2)*129+192≤708*max 1 r := by omega
  rw [Nat.add_comm]
  apply Nat.le_trans (Nat.add_le_add u v)
  rw [←Nat.mul_assoc,←Nat.add_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ w

#print axioms issue
#print axioms cap
end PortPathLead
