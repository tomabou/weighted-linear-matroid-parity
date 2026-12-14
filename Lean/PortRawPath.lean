import PortPathLead
import PortRosterTransaction
import PortRosterPath

/-! Replay an extended, raw, ungrouped, physical visit list. Derive the side marks,
matching order and concrete post-state on the extended chart, then pay
for the whole executable transaction against the very same ledger. -/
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

structure Resident (t : Table) (u : Input F P) (d : Bid) (S : Labels) (B N : List Nat)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) : Prop where
  banks : Banks t u d S x
  buffer : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)
  old : held u.n v s
  empty : x.result=[]
  layout : Layout t u x
  data : Encoded t u r x
  all : Shows (physical u.n) r false B N

structure Cut (u : Input F P) (B N R C : List Nat) : Prop where
  live : PortLedger.UniqueIn (R++C) (List.range (physical u.n))
  left : R⊆B
  right : C⊆N

structure Returned (t : Table) (u : Input F P) (d : Bid) (S : Labels) (B N : List Nat)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (R C : List Nat) (xs : Pairs) (resume : Nat) (z : Ctrl F P) : Prop where
  current : Resident t u d (travel S xs) B N (book u.n v s xs) (store u.n s xs) z r
  actual : ∃ y, Frame t u x y ∧ Result t u d S v s xs y resume (tape y) z
  legal : Legal (physical u.n) (eval s) xs
  rows : (xs.map Prod.fst).Perm R
  cols : (xs.map Prod.snd).Perm C
  fixed : ∀ i, extent t u+64*u.n≤i → i<x.index (header t+1) → z.index i=x.index i
  field : ∀ i, RollRoute.reserve t≤i → i<x.index (header t+1) → z.field i=x.field i
  values : z.value=x.value
  pc : z.pc=resume

omit [IntModule P] [LE P] [DecidableLE P] in
theorem post {r₁ : Roster} (h : Resident t u d S B N v s x r) (fr : Frame t u x y)
    (mem : Encoded t u r₁ y) (all : Shows (physical u.n) r₁ false B N)
    (legal : Legal (physical u.n) (eval s) xs) (left : (xs.map Prod.fst).Perm R)
    (right : (xs.map Prod.snd).Perm C)
    (out : Result t u d S v s xs y resume (tape y) z) :
    Returned t u d S B N v s x r₁ R C xs resume z := by
  have lay := fr.layout h.layout
  obtain ⟨low,small,high,le⟩ := PortRoster.bounds t u
  have top : y.index (header t+1)=x.index (header t+1) :=
    fr.same _ (by omega) (.inl small) (.inl (by omega))
  refine ⟨⟨out.banks,out.buffer,out.stored,out.result.trans (fr.res.trans h.empty),
    ⟨out.buffer.live.dim,out.banks.manifest.pairs,lay.small,Nat.le_trans lay.room out.base⟩,
    ?_,all⟩,⟨y,fr,out⟩,legal,left,right,?_,?_,out.value.trans fr.val,out.pc⟩
  · intro i hi
    exact (out.caller _ (Nat.le_add_right _ _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) lay.room)).trans (mem i hi)
  · intro i l p
    have b : i<y.index (header t+1) := by rw [top];exact p
    refine (out.caller i (by omega) b).trans (fr.same i (by omega) ?_ (.inr l))
    exact .inr (Nat.le_trans (Nat.le_add_right _ _) (by change extent t u≤i;omega))
  intro i l p
  have b : i<y.index (header t+1) := by rw [top];exact p
  exact (out.field i l b).trans (congrFun fr.field _)

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem issue (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : (R++C).length≤PortLedger.names (lines u.m u.n) schedule.record)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true)
    {continuation : Pairs → Ctrl F P → Prop}
    (done : ∀ xs z, Returned a.tab u d S B N v s x (selected r L) R C xs resume z → continuation xs z) :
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
  refine PortPathLead.issue legal hc plan site.site.bitmap input lead (PortPathLead.cap fee cap total)
    (mode _ _ _ _) ?_ ?_
  · rcases live with l|rfl
    · exact .inl (List.length_pos_iff.mp (by rw [len]; exact List.length_pos_iff.mpr l))
    exact .inr rfl
  intro z out
  exact done _ _ (post h fr mem all plan.legal (plan.rows.trans perm.1)
    (plan.cols.trans perm.2) out)

theorem execute (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S B N v s x r) (cut : Cut u B N R C)
    (sizeBound : (R++C).length≤PortLedger.names (lines u.m u.n) schedule.record)
    (only : ParityNonzero.Only (eval s) R C f) (walk : L.Perm (R++C))
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true) :
    ∃ xs z j, Returned a.tab u d S B N v s x (selected r L) R C xs resume z ∧
      size (book u.n v s xs)=size v+R.length ∧ Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) x z j ∧
      j≤cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) := by
  obtain ⟨pairs,growth,call⟩ := issue legal hc schedule unused site h cut sizeBound only walk slots length pc sc deg
    close live (continuation:=fun xs z=>Returned a.tab u d S B N v s x (selected r L) R C xs resume z)
    (fun _ _ h=>h)
  have progress : size v<size (book u.n v s pairs) ∨
      charge close u.n v (book u.n v s pairs)=diff (tab u.n (book u.n v s pairs)) (spent u.n v) := by
    rcases live with l|rfl
    · exact .inl (by rw [growth];exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr l))
    exact .inr rfl
  obtain ⟨ok,_,z,j,e,cost,ret⟩ :=
    call.realize (Nat.lt_of_lt_of_le legal.1 legal.2.1) (mode _ _ _ _) progress
  exact ⟨pairs,z,j,ret,growth,ok,e,cost⟩

#print axioms post
#print axioms issue
#print axioms execute
end PortRawPath
