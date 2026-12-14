import PortChartGaugeSpool

/-! A raw physical path, retaining the two words of each pivot. Same layout and budget as the ordinary route. -/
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

theorem issueTracked (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤708*(max 1 xs.length*(physical u.n*width u.n)))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → PortReplayRun.Spool a.tab u y xs → post y) :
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
    (PortReplayRun.closeTracked legal minimum plan.legal mode work site.replay
      (fun _ g => done _ (transfer pre g)))



end PortPathLead

namespace PortRawPath
open PortRosterTransaction (charge mode)
open PortRosterPath (Linked start)
open PortRoster.Picks (selected)
open PeelArray (Block bound)
open PortChart (queueBase)
open Lean.Grind PortPrefix PortBill PortDispatchLedger
open PortSlotBijection (slot)


open PortPivotSeries (book store)
open PortChart (Labels tape travel extent)
open PortPivot (Bid)
open PortController (step)
open PortTransaction (entry)
open PortStencilNext (addr)
open PortRoster (Roster Layout Encoded Shows Frame)
open PortRosterLead (anchor)
open PortRankLedger (Billed)
open PortRoute (Route)
open StencilPivotQueue (Pairs)
open StencilPort (header)
open FiveStore (Store)
open RollCode (pack)
open RollKernel (Recipe)
open TensorBlocks (Table)
open ParityCode ParityRectRun

variable {k c deg ret reject resume : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {front back pre more : Program} {t : Table}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {v : Book F P} {u : Input F P} {s : Store F} {x y z : Ctrl F P}
  {Q Q' : ParityInit.Table Nat F} {S : Labels} {d : Bid}
  {R C L : List Nat} {f : Nat→Nat} {xs : Pairs} {r : Roster}

open PortBatchArchive (Banks)
open PortPivotBook (held)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open FiveStore (eval)
open PortReplayRun (Result)
open PortPivotSeries (Legal)
variable {B N : List Nat}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem issueTracked (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : (R++C).length≤PortLedger.names (lines u.m u.n) schedule.record)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true)
    {continuation : Pairs → Ctrl F P → Prop}
    (done : ∀ xs z, Returned a.tab u d S B N v s x (selected r L) R C xs resume z → PortReplayRun.Spool a.tab u z xs → continuation xs z) :
    ∃ xs, size (book u.n v s xs)=size v+R.length ∧
      Route a ret front back sc u c deg v (book u.n v s xs)
        (charge close u.n v (book u.n v s xs)) x (continuation xs) := by
  have live' := cut.live
  obtain ⟨w,i,g,fee,pc1,f1,enc,all,sel⟩ := PortRosterPath.run legal sc site pc h.layout h.data
    h.all cut.left cut.right walk (walk.nodup_iff.mpr live'.1) slots length
    (fun _ hi=>List.mem_range.mp (live'.2 (walk.mem_iff.mp hi)))
  obtain ⟨y,j,e,cap,pc',f2,mem,marked⟩ :=
    PortRosterLead.run legal sc site.site pc1 (f1.layout h.layout) enc sel
  have fr := f1.trans f2
  have input : PortBitmapSite.Active a u d S v s R C f y (tape y)
      (PortChart.addr (entry a (anchor a (start a pre) resume) resume)) := by
    refine ⟨?_,fr.buffer h.layout h.buffer,marked,h.old,live',only⟩
    rw [←pc']
    exact ⟨fr.tracks h.banks.tracked,fr.manifest h.banks.manifest,
      Nat.le_trans (Nat.le_add_right _ _) (fr.layout h.layout).room⟩
  have eq : C.length=R.length := by
    simpa using (PortForcedMatch.begin live'.1 only).paired.length_eq
  rw [List.length_append] at sizeBound
  obtain ⟨pairs,q,plan⟩ := PortBitmapTransaction.prepare legal schedule unused (by omega) input
  have lead : Segment (step (body a ret front back) sc u) x
      (pack y (tape y) (PortChart.addr (entry a (anchor a (start a pre) resume) resume))) (j+i) := by
    rw [←pc']
    exact PortController.join g e
  have perm := PortBitmap.pair live'.1 (fun _ hi => List.mem_range.mp (live'.2 hi))
  have len := (plan.rows.trans perm.1).length_eq
  rw [List.length_map] at len
  refine ⟨pairs,by rw [(PortPivotSeries.extension u.n v plan.legal).2,len],?_⟩
  have through := (plan.cols.trans perm.2).length_eq
  rw [List.length_map] at through
  have total : L.length=2*pairs.length := by
    rw [walk.length_eq,List.length_append]
    omega
  refine PortPathLead.issueTracked legal hc plan site.site.bitmap input lead (PortPathLead.cap fee cap total)
    (mode _ _ _ _) ?_ ?_
  · rcases live with l|rfl
    · exact .inl (List.length_pos_iff.mp (by rw [len]; exact List.length_pos_iff.mpr l))
    exact .inr rfl
  intro z out
  exact done _ _ (post h fr mem all plan.legal (plan.rows.trans perm.1)
    (plan.cols.trans perm.2) out)

theorem executeTracked (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : (R++C).length≤PortLedger.names (lines u.m u.n) schedule.record)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true) :
    ∃ xs z j, Returned a.tab u d S B N v s x (selected r L) R C xs resume z ∧
      PortReplayRun.Spool a.tab u z xs ∧ size (book u.n v s xs)=size v+R.length ∧ Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) x z j ∧
      j≤cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) := by
  obtain ⟨pairs,growth,call⟩ := issueTracked legal hc schedule unused site h cut sizeBound only walk slots length pc sc deg
    close live (continuation:=fun xs z=>Returned a.tab u d S B N v s x (selected r L) R C xs resume z ∧ PortReplayRun.Spool a.tab u z xs)
    (fun _ _ h spool=>⟨h,spool⟩)
  have progress : size v<size (book u.n v s pairs) ∨
      charge close u.n v (book u.n v s pairs)=diff (tab u.n (book u.n v s pairs)) (spent u.n v) := by
    rcases live with l|rfl
    · exact .inl (by rw [growth];exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr l))
    exact .inr rfl
  obtain ⟨ok,_,z,j,e,cost,ret⟩ :=
    call.realize (Nat.lt_of_lt_of_le legal.1 legal.2.1) (mode _ _ _ _) progress
  exact ⟨pairs,z,j,ret.1,ret.2,growth,ok,e,cost⟩


#print axioms issueTracked
#print axioms executeTracked
end PortRawPath

