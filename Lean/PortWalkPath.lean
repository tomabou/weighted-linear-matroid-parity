import PortFreshMeter
import PortFreshHold
import PortRawPath
import ForestWalkCut

/-! The exact chronological mixed-shelf walk supplies its entire
support certificate and the phase ledger supplies its slot limits.
Only the communicated raw labels are consumed by the executable. -/
namespace PortWalkPath
open Lean.Grind PortPrefix PortBill PortDispatchLedger
open PortRosterTransaction (charge mode)
open PortRosterPath (Linked)
open PortRoster.Picks (selected)
open PeelArray (Block)
open PortChart (queueBase Labels extent)
open PortPivotSeries (book store ambient)
open PortPivot (Bid)
open PortController (step)
open PortStencilNext (addr)
open PortRoster (Roster)
open PortRawPath (Resident Returned)
open PortFreshBank (Loaded Meter)
open PortLedger (Record cuts)
open StencilPivotQueue (Pairs)
open StencilPort (header)
open FiveStore (Store eval)
open RollKernel (Recipe)
open TensorBlocks (Table)
open ParityCode ParityRectRun
open ForestLine.Executable (Shelf Desk)
open BoardCalendar (Log History)

variable {k c deg ret reject resume : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {front back pre more : Program} {t : Table}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {v : Book F P} {u : Input F P} {s : Store F} {x y z : Ctrl F P} {q : Log F P}
  {S : Labels} {d : Bid} {R C L ys : List Nat} {xs : Pairs} {r : Roster}
  {e : Record} {sc : Scalars P}

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

abbrev rows (q : Log F P) (L : List Nat) := q.desk.shelf.chosenRows L
abbrev cols (q : Log F P) (L : List Nat) := q.desk.shelf.chosenCols L

structure Prepared (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (q : Log F P) (ys : List Nat) (e : Record) : Prop where
  resident : Resident t u d S q.desk.shelf.rows q.desk.shelf.cols v s x r
  loaded : Loaded t u e q x ys
  meter : Meter (lines u.m u.n) (cuts e.start).length q ys
  matrix : ∀ i∈q.desk.shelf.rows, ∀ j∈q.desk.shelf.cols,q.desk.shelf.M i j=eval s i j

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Prepared.cut (h : Prepared t u d S v s x r q ys e) (ok : q.desk.shelf.Cut L) :
    PortRawPath.Cut u q.desk.shelf.rows q.desk.shelf.cols (rows q L) (cols q L) ∧
    (rows q L++cols q L).length ≤ PortLedger.names (lines u.m u.n) e ∧
    ∃ f, ParityNonzero.Only (eval s) (rows q L) (cols q L) f := by
  have l := q.desk.shelf.rowSub L
  have b := q.desk.shelf.colSub L
  have sub : rows q L++cols q L⊆q.desk.shelf.axes := by
    intro i m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h=>l h) (fun h=>b h))
  exact ⟨⟨⟨ok.unique,fun _ m=>List.mem_range.mpr (h.loaded.stock.high _ (sub m))⟩,l,b⟩,
    Nat.le_trans (PortLedger.placed ⟨ok.unique,sub⟩) (h.meter.limit h.loaded.stock),
    ok.ordinary _ (fun i hi j hj=>h.matrix _ (l hi) _ (b hj))⟩

def next (q : Log F P) (s : Store F) (xs : Pairs) :=
  q.paste (ambient (eval s) xs) q.desk.shelf.K

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Prepared.post (h : Prepared t u d S v s x r q ys e)
    (out : Returned t u d S q.desk.shelf.rows q.desk.shelf.cols v s x
      (selected r L) R C xs resume y) :
    Prepared t u d (PortChart.travel S xs) (book u.n v s xs) (store u.n s xs) y
      (selected r L) (next q s xs) ys e := by
  obtain ⟨w,fr,result⟩ := out.actual
  have a := h.loaded.roster fr
  have g := h.loaded
  refine ⟨out.current,
    ⟨⟨out.current.layout,out.current.banks.manifest.rank,Nat.le_trans a.space.high result.base,
      g.space.even,g.space.legal⟩,g.stored.keep (fun i lo hi=>out.fixed i lo
        (Nat.lt_of_lt_of_le hi g.space.high)),g.stock.toReady.paste _ _,g.stock.account⟩,
    h.meter.paste _ _,?_⟩
  intro i _ j _
  exact (congrFun (congrFun result.dense i) j).symm

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem execute (legal : u.Legal) (hc : 772+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Prepared a.tab u d S v s x r q ys schedule.record)
    (cut : q.desk.shelf.Cut L)
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) :
    ∃ xs z j, Returned a.tab u d S q.desk.shelf.rows q.desk.shelf.cols v s x
        (selected r L) (rows q L) (cols q L) xs resume z ∧
      size (book u.n v s xs)=size v+(rows q L).length ∧
      size v<size (book u.n v s xs) ∧ Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) x z j ∧
      j≤cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) ∧
      History sc q (next q s xs) ∧
      Prepared a.tab u d (PortChart.travel S xs) (book u.n v s xs) (store u.n s xs) z
        (selected r L) (next q s xs) ys schedule.record := by
  obtain ⟨a,sizeBound,f,only⟩ := h.cut cut
  obtain ⟨pairs,z,j,g,eq,ok,run,cap⟩ :=
    PortRawPath.execute legal hc schedule unused site h.resident a sizeBound only cut.listed
      slots length pc sc deg close (.inl cut.live)
  exact ⟨pairs,z,j,g,eq,by rw [eq];exact Nat.lt_add_of_pos_right cut.timed.1,ok,run,cap,
    .matrix _ _ _,h.post g⟩

#print axioms Prepared.cut
#print axioms Prepared.post
#print axioms execute
end PortWalkPath
