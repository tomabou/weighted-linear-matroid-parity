import PortBitmapTransaction
import PortChartBound
import PortSlotExchange

/-!
Physical exchange specified by two sets of original logical labels.
The caller does not supply a physical matching, its order, a raw-slot
cardinality bound, a preserved slot injection, a post-book proof,
or a post-chart. All of these follow from the initial representation,
the logical cut, and the actual output of the bitmap/peeling program.
The two bitmaps must already name the selected slots. This lemma applies
to the unextended original/penalty/start chart (not arbitrary dummies).
-/
namespace PortLogicalTransaction
open Lean.Grind PortPrefix PortBill PortDispatchLedger
open PortSlotBijection (slot Disjoint)
open PortSlotExchange (Cut)
open PortPivotSeries (book store)
open PortPivotBook (held)
open PortChart (Labels tape travel queueBase Job Cmd)
open PortChart.Logical (Bound Path evenLabels initial)
open PortPivot (Bid phase2)
open PortController (span step)
open PortTransaction (entry)
open PortStencilNext (addr)
open PortBitmapSite (Active Linked)
open PortBitmapTransaction (Plan)
open PortReplayRun (Result)
open StencilPivotQueue (Pairs)
open FiveStore (Store)
open RollCode (pack)
open RollKernel (Recipe)
open TensorBlocks (Table)
open ParityCode ParityRectRun

variable {k c deg ret reject resume q : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {front back anchor more : Program} {t : Table}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {v : Book F P} {u : Input F P} {s : Store F} {x y : Ctrl F P}
  {Q Q' : ParityInit.Table Nat F} {S : Labels} {d : Bid}
  {R C : List Nat} {f : Nat→Nat} {xs : Pairs}

structure State (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (Q : ParityInit.Table Nat F) (v : Book F P) (s : Store F) (x : Ctrl F P) : Prop where
  chart : Bound t u d s S Q x
  safe : Disjoint S
  old : held u.n v s
  empty : x.result=[]

section
variable [LT P] [DecidableEq P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem start {price : Cmd} {D : Job F P} (h : PortTracked.Start t price D x) :
    State t D.u D.d (initial (phase2 D.u D.d).B) (phase2 D.u D.d)
      (PortBufferStart.blank (phase2 D.u D.d).M) (FiveStore.initial (phase2 D.u D.d).M) x :=
  ⟨PortChart.Logical.fromStart h,PortSlotBijection.start _,rfl,h.empty⟩
end

def Marked (t : Table) (u : Input F P) (S : Labels) (R C : List Nat) (x : Ctrl F P) :=
  PortBitmap.Marked (physical u.n) (queueBase t u)
    (R.map (slot S)) (C.map (slot S)) (tape x)

structure Step (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (Q : ParityInit.Table Nat F) (v : Book F P) (s : Store F) (x : Ctrl F P)
    (R C : List Nat) (xs : Pairs) (resume : Nat) (Q' : ParityInit.Table Nat F)
    (y : Ctrl F P) : Prop where
  state : State t u d (travel S xs) Q' (book u.n v s xs) (store u.n s xs) y
  path : Path S Q xs Q'
  update : ∀ i, i∈Q'.B ↔ (i∈Q.B ∧ i∉R) ∨ i∈C
  rows : (xs.map Prod.fst).Perm (R.map (slot S))
  cols : (xs.map Prod.snd).Perm (C.map (slot S))
  length : xs.length=R.length
  output : Result t u d (evenLabels S) v s xs x resume (tape x) y

omit [IntModule P] [LE P] [DecidableLE P] in
theorem active (h : State a.tab u d S Q v s x)
    (cut : Cut Q R C) (only : ParityNonzero.Only Q.M R C f)
    (bytes : Marked a.tab u S R C x)
    (pc : x.pc=addr (entry a anchor resume)) :
    ∃ g, Active a u d (evenLabels S) v s (R.map (slot S)) (C.map (slot S))
      g x (tape x) (addr (entry a anchor resume)) := by
  obtain ⟨g,ok⟩ := PortSlotBijection.transport h.safe h.chart.image cut.2.2.1 cut.2.2.2 only
  refine ⟨g,?_,h.chart.buffer,bytes,h.old,cut.live h.chart.image h.safe,ok⟩
  rw [←pc]
  exact h.chart.banks

variable [DecidableEq P]

theorem space (h : State t u d S Q v s x) (cut : Cut Q R C)
    (only : ParityNonzero.Only Q.M R C f) (g : PortPivotTickets.Table u.m u.n v) :
    2*(R.map (slot S)).length≤PortLedger.names (lines u.m u.n) g.record := by
  have selected := cut.distinct h.chart.image
  have lim := PortLedger.placed selected
  have eq : C.length=R.length := by
    simpa using (PortForcedMatch.begin selected.1 only).paired.length_eq
  rw [List.length_append,List.length_range,eq] at lim
  rw [List.length_map]
  unfold span at lim
  unfold lines PortLedger.names
  omega

theorem result (h : State t u d S Q v s x) (cut : Cut Q R C)
    (plan : Plan u.m u.n v s (R.map (slot S)) (C.map (slot S)) xs q)
    (out : Result t u d (evenLabels S) v s xs x resume (tape x) y) :
    ∃ Q', Step t u d S Q v s x R C xs resume Q' y := by
  obtain ⟨Q',path,bound⟩ := h.chart.exchange plan.legal out
  have live := cut.live h.chart.image h.safe
  have m := PortBitmap.pair live.1 (fun _ hi => List.mem_range.mp (live.2 hi))
  have rp := plan.rows.trans m.1
  have cp := plan.cols.trans m.2
  have eq := rp.length_eq
  rw [List.length_map,List.length_map] at eq
  exact ⟨Q',⟨bound,PortSlotBijection.travel_safe h.safe h.chart.image path,
    out.stored,out.result.trans h.empty⟩, path,cut.exact h.chart.image h.safe bound.image rp cp,
    rp,cp,eq,out⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem execute (legal : u.Legal) (hc : 64+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume anchor more)
    (h : State a.tab u d S Q v s x) (cut : Cut Q R C)
    (only : ParityNonzero.Only Q.M R C f) (bytes : Marked a.tab u S R C x)
    (pc : x.pc=addr (entry a anchor resume)) (sc : Scalars P) (deg : Nat) :
    ∃ xs Q' y l, Step a.tab u d S Q v s x R C xs resume Q' y ∧
      Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) x y l ∧
      l≤cost (diff (tab u.n (book u.n v s xs)) (spent u.n v))
        (PortResidual.tariff a c deg u.n) := by
  obtain ⟨_,input⟩ := active h cut only bytes pc
  obtain ⟨pairs,_,z,l,plan,ok,e,pay,out⟩ :=
    PortBitmapTransaction.execute legal hc schedule unused (space h cut only schedule) site input sc deg
  obtain ⟨next,update⟩ := result h cut plan out
  rw [←pc] at e
  exact ⟨pairs,next,z,l,update,ok,e,pay⟩

#print axioms start
#print axioms active
#print axioms space
#print axioms result
#print axioms execute
end PortLogicalTransaction
