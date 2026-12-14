import PortEpochPeel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortPeelRoute
open Lean.Grind PortPrefix PortBill PortDispatchLedger PortBatchArchive PortPeelAttach
open PortPivotBook (held)
open PortPivotSeries (book)
open PortRankLedger (Billed)
open PortChart (Labels queueBase)
open PortPivot (Bid)
open PortRoute (Route)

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
     [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {a : Recipe .rect (2*k) (4*k+1)}
    {reject ret done i : Nat} {front back more pre : Program} {post : Ctrl F P→Prop}

theorem issueEpoch (hn : 0<u.n) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (plan : PortEpochPeel.Plan u.m u.n v s rows cols xs q) (site : Site a ret front back reject done pre more)
    (input : Active a u d L v s rows cols f ctrl x pre)
    (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr pre)) i)
    (cap : i≤cost bill (prices u.n b deg (kernel a u.n)))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : rows≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (finish : Closing a ret front back sc u d L v s xs ctrl done x c deg bill post) :
    ∃ y l, Segment (step (body a ret front back) sc u) start y l ∧
      l ≤ cost bill (PortResidual.tariff a c deg u.n) ∧ post y :=
  PortEpochRun.attach hn hc plan site lead cap input.banks input.held mode work
    (PortPeelLead.run a reject done sc u ctrl pre more input.buffer input.data plan.slots
      input.live.1 input.unique (fun _ hi => List.mem_range.mp (input.live.2 hi)) plan.answer)
    finish

end PortPeelRoute

namespace PortEpochBitmap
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
     [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat} {i : Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {post : Ctrl F P→Prop}

abbrev Plan (m n : Nat) (v : Book F P) (s : Store F)
    (rows cols : List Nat) (xs : Pairs) (q : Nat) :=
  PortEpochPeel.Plan m n v s (order (physical n) rows) (order (physical n) cols) xs q

omit [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem prepare (space : 5*rows.length+1≤2*physical u.n)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume))) :
    ∃ xs q, Plan u.m u.n v s rows cols xs q := by
  have small : PeelArray.bound (physical u.n) (rows++cols) :=
    fun _ hi => List.mem_range.mp (input.live.2 hi)
  have r := (PortBitmap.pair input.live.1 small).1.length_eq
  exact PortEpochPeel.prepare (by rw [r];exact space)
    ⟨PortBitmap.distinct input.live.1 small, fun _ hi => List.mem_range.mpr
      (PortBitmap.boundBoth _ _ _ _ hi)⟩ (PortBitmap.unique input.live.1 small input.unique)

end PortEpochBitmap
namespace PortPathLead
open Lean.Grind PortBill PortPrefix PortDispatchLedger
open PortPivotSeries (book)
open PortRankLedger (Billed)
open PortChart (Labels)
open PortPivot (Bid)
open PortRoute (Route)
open PortReplayRun (Result)
open PortTransaction (entry)
open PortEpochBitmap (Plan)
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
     [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
    {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat} {i : Nat}
    {x : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {post : Ctrl F P→Prop}

theorem issueEpoch (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (plan : Plan u.m u.n v s rows cols xs q)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume)))
    (lead : Segment (step (body a ret front back) sc u) start
        (pack ctrl x (addr (entry a anchor resume))) i)
    (cap : i≤708*(max 1 xs.length*(physical u.n*width u.n)))
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → PortReplayRun.Spool a.tab u y xs → post y) :
    ∃ y l, Segment (step (body a ret front back) sc u) start y l ∧
      l ≤ cost bill (PortResidual.tariff a c deg u.n) ∧ post y := by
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
  exact PortPeelRoute.issueEpoch (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc plan site.solver active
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

variable  [Std.IsLinearOrder P] [OrderedAdd P]

theorem issueEpoch (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : 5*R.length+1≤2*physical u.n)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true)
    {continuation : Pairs → Ctrl F P → Prop}
    (done : ∀ xs z, Returned a.tab u d S B N v s x (selected r L) R C xs resume z → PortReplayRun.Spool a.tab u z xs → continuation xs z) :
    ∃ xs, size (book u.n v s xs)=size v+R.length ∧
      ∃ z j, Segment (step (body a ret front back) sc u) x z j ∧
        j ≤ cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) ∧
        continuation xs z := by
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
  obtain ⟨pairs,q,plan⟩ := PortEpochBitmap.prepare sizeBound input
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
  refine PortPathLead.issueEpoch (deg:=deg) (bill:=charge close u.n v (book u.n v s pairs)) legal hc plan site.site.bitmap input lead (PortPathLead.cap fee cap total)
    (mode _ _ _ _) ?_ ?_
  · rcases live with l|rfl
    · exact .inl (List.length_pos_iff.mp (by rw [len]; exact List.length_pos_iff.mpr l))
    exact .inr rfl
  intro z out
  exact done _ _ (post h fr mem all plan.legal (plan.rows.trans perm.1)
    (plan.cols.trans perm.2) out)

theorem executeEpoch (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : 5*R.length+1≤2*physical u.n)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true) :
    ∃ xs z j, Returned a.tab u d S B N v s x (selected r L) R C xs resume z ∧
      PortReplayRun.Spool a.tab u z xs ∧ size (book u.n v s xs)=size v+R.length ∧
      Segment (step (body a ret front back) sc u) x z j ∧
      j≤cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) := by
  obtain ⟨pairs,growth,z,j,seg,pay,done,keep⟩ := issueEpoch legal hc site h cut sizeBound only walk slots length pc sc deg
    close live (continuation:=fun xs z=>Returned a.tab u d S B N v s x (selected r L) R C xs resume z ∧ PortReplayRun.Spool a.tab u z xs)
    (fun _ _ h spool=>⟨h,spool⟩)
  exact ⟨pairs,z,j,done,keep,growth,seg,pay⟩
#print axioms executeEpoch
end PortRawPath

