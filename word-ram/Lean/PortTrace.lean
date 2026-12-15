import PortLedger
import FiveIndexCost
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A concrete debit system for the dense adaptive specification. Tags are
proof annotations, not an oracle consulted by the buffered execution.
An unlabelled query can be covered by a height-bucket visit or a sweep;
no global bounds on reads, rank insertions or rebuilds are inputs.
-/
namespace PortTrace
open Lean.Grind PortLedger FiveAdaptive FiveRoundsWork FiveStoreBudget
open FiveScan (grid extent)
open FiveScanCost (capacity)
open FiveScanOuter (Chain)

abbrev Ticket := Nat × Nat × Nat
def slots (tag count width : Nat) : List Ticket :=
  (grid (List.range count) (List.range width)).map (fun ij => (tag,ij))

theorem slot_count (tag count width : Nat) :
    (slots tag count width).length = count*width := by
  simp only [slots,List.length_map,extent,List.length_range]

/-- Row and column lists of the single pivots in the transaction;
one physical name cannot be pivoted twice. -/
structure Exchange where
  rows : List Nat
  cols : List Nat

def Balanced (g : Nat) (d : Record) (x : Exchange) :=
  x.rows.length = x.cols.length ∧ UniqueIn (x.rows ++ x.cols) (List.range (names g d))

/-- Tag, ordinal of the triggering event, local lane. An occurrence,
rather than an underlying bud name, addresses each promotion. -/
def reservations (d : Record) (x : Exchange) : List Ticket :=
  slots 0 (absorbed d + expanded d) 2 ++ -- sparse releases
  slots 1 (created d) 5 ++               -- two writes and a pivot
  slots 2 (expanded d) 5 ++              -- a pivot and two deletions
  slots 3 d.inside.length 2 ++            -- copies
  slots 4 x.rows.length 3 ++             -- main transaction
  slots 5 d.inside.length 2 ++            -- retire old dummies
  slots 6 d.inside.length 4 ++            -- two directed sweeps
  slots 7 (cuts d.last).length 2 ++       -- untouched correction
  slots 8 2 2                            -- two consumed sources

theorem reserve_count {g : Nat} {d : Record} {x : Exchange}
    (v : Totals g d) (ex : Balanced g d x) :
    (reservations d x).length ≤ 111*g + 4 := by
  have size := placed ex.2
  have same := ex.1
  rw [List.length_append,List.length_range] at size
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := v
  simp only [reservations,List.length_append,slot_count]
  omega

variable {F Q O : Type} {N g : Nat}

/-- The attached ticket is consulted for rank edits and promotions only.
A reset gets one of three distinct stage numbers. -/
structure Annotation (F : Type) where
  op : FiveStore.Op F
  ticket : Ticket
  stage : Nat

def rankSlot (a : Annotation F) : List Ticket :=
  match a.op with
  | .rank _ _ | .retireRow _ | .retireCol _ => [a.ticket]
  | _ => []

def stageSlot (a : Annotation F) : List Nat :=
  match a.op with
  | .reset => [a.stage]
  | _ => []

theorem tally (xs : List (Annotation F)) :
    adds (xs.map Annotation.op) = (xs.flatMap rankSlot).length ∧
    forced (xs.map Annotation.op) = (xs.flatMap stageSlot).length := by
  induction xs with
  | nil => simp [adds,forced]
  | cons x xs ih =>
    obtain ⟨op,code,t⟩ := x
    cases op <;> simp only [adds,forced,credit,force,rankSlot,stageSlot,List.map_cons,
      List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at * <;>
      omega

def SeparateTickets (xs : List (Annotation F)) (pool : List Ticket) :=
  (xs.flatMap rankSlot).Nodup ∧ (xs.flatMap rankSlot) ⊆ pool ∧
  UniqueIn (xs.flatMap stageSlot) (List.range 3)

theorem edits {xs : List (Annotation F)} {pool : List Ticket}
    (h : SeparateTickets xs pool) :
    adds (xs.map Annotation.op) ≤ pool.length ∧ forced (xs.map Annotation.op) ≤ 3 := by
  rw [(tally xs).1,(tally xs).2]
  exact ⟨capacity h.1 h.2.1,by simpa using placed h.2.2⟩

/-- The row/column argument is the same physical index as in the store.
Each sweep receives one lane of a factor, or of a full-table pass. -/
structure Sweep where
  key : Ticket × Nat
  row : Bool
  center : Nat
  axes : List Nat

def Sweep.probes (e : Sweep) : List (Nat × Nat) :=
  e.axes.map (fun i => if e.row then (e.center,i) else (i,e.center))

def sweepKeys (N : Nat) (pool : List Ticket) :=
  grid (pool ++ slots 9 N 1) (List.range 8)

structure Booked (N : Nat) (pool : List Ticket) (xs : List Sweep) : Prop where
  once : (xs.map Sweep.key).Nodup
  localKey : xs.map Sweep.key ⊆ sweepKeys N pool
  coords : ∀ x ∈ xs, UniqueIn x.axes (List.range N)

theorem sum_width {α β : Type} {xs : List α} {f : α → List β}
    (h : ∀ x ∈ xs, (f x).length ≤ N) :
    (xs.flatMap f).length ≤ xs.length*N := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      (h _ List.mem_cons_self)

theorem sweep_count {pool : List Ticket} {xs : List Sweep}
    (h : Booked N pool xs) :
    (xs.flatMap Sweep.probes).length ≤ (pool.length + N)*8*N := by
  have size := capacity h.once h.localKey
  simp only [List.length_map,sweepKeys,extent,List.length_append,slot_count,
    List.length_range,Nat.mul_one] at size
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
  apply sum_width
  intro x hx
  simpa only [Sweep.probes,List.length_map,List.length_range] using placed (h.coords x hx)

variable [IntModule Q] [DecidableEq Q]

/-- Only the scanned senders' heights need be distinct, not all heights
of the completed search. There is no fixed-partition hypothesis. -/
structure Indexed (N : Nat) (p : Pass Q) : Prop where
  axis : UniqueIn p.axis (List.range N)
  heights : (p.senders.map p.g.h).Nodup

theorem distinct {p : Pass Q} (h : Indexed N p) :
    (visits p).Nodup := by
  have aux (ss : List Nat) (nd : (ss.map p.g.h).Nodup) :
      (ss.flatMap (bucket p)).Nodup := by
    induction ss with
    | nil => exact .nil
    | cons s ss ih =>
      rw [List.map_cons] at nd
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨h.axis.1.filter _,ih tail,?_⟩
      rintro i hi j hj rfl
      obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hj
      have same : p.g.h s = p.g.h t :=
        (_root_.of_decide_eq_true (List.mem_filter.mp hi).2).trans
          (_root_.of_decide_eq_true (List.mem_filter.mp mem).2).symm
      exact fresh (List.mem_map.mpr ⟨t,ht,same.symm⟩)
  exact aux _ h.heights

def rowPairs (p : Pass Q) (x : Nat) : List (Nat × Nat) :=
  (bucket p x).map (fun y => if p.g.pos x then (x,y) else (y,x))

def probes (p : Pass Q) := p.senders.flatMap (rowPairs p)

theorem pass_count {p : Pass Q} (h : Indexed N p) : (probes p).length ≤ N := by
  have same : (probes p).length = (visits p).length := by
    simp only [probes,visits,List.length_flatMap,rowPairs,List.length_map]
  rw [same]
  apply small (distinct h)
  intro i hi
  obtain ⟨_,_,z⟩ := List.mem_flatMap.mp hi
  exact List.mem_range.mp (h.axis.2 (List.mem_filter.mp z).1)

structure Search (Q : Type) where
  event : Event
  start : Pass Q
  again : Option (Pass Q)
  owner : Nat → Nat
  jobs : List Batch

def Search.runs (s : Search Q) := s.start :: s.again.toList
def Search.reads (s : Search Q) := s.runs.flatMap probes

structure Good (N : Nat) (s : Search Q) : Prop where
  indexed : ∀ p ∈ s.runs, Indexed N p
  graft : Visits N s.owner [] s.jobs

theorem reads {ss : List (Search Q)} (h : ∀ s ∈ ss, Good N s) :
    (ss.flatMap Search.reads).length ≤ ss.length*(2*N) := by
  apply sum_width
  intro s hs
  apply Nat.le_trans (sum_width (fun p hp => pass_count ((h s hs).indexed p hp)))
  apply Nat.mul_le_mul_right
  unfold Search.runs
  cases s.again <;> simp

omit [IntModule Q] [DecidableEq Q] in
theorem graft {ss : List (Search Q)} (h : ∀ s ∈ ss, Good N s) :
    (cells (ss.flatMap Search.jobs)).length ≤ ss.length*N := by
  unfold cells
  rw [List.flatMap_assoc]
  exact sum_width (fun s hs => charge ((h s hs).graft))

/-- Permutation with unused slack: interleaving is allowed but
multiplicity cannot be discarded. -/
def Covered {α : Type} (xs ys : List α) := ∃ rest, (xs ++ rest).Perm ys

theorem covered {α : Type} {xs ys : List α} (h : Covered xs ys) :
    xs.length ≤ ys.length := by
  obtain ⟨rest,perm⟩ := h
  have eq := perm.length_eq
  rw [List.length_append] at eq
  omega

variable [Field F] [DecidableEq F] [LE Q] [DecidableLE Q]

structure Schedule (g N : Nat) (l : Log F Q O) where
  record : Record
  valid : Valid g record
  exchange : Exchange
  exchangeOK : Balanced g record exchange
  edits : List (Annotation F)
  editEq : l.edits = edits.map Annotation.op
  tickets : SeparateTickets edits (reservations record exchange)
  layout : FiveStoreLayout.Separate FiveStoreLayout.empty l.edits
  searches : List (Search Q)
  eventEq : searches.map Search.event =
      record.out.map Outside.event ++ [.idle] ++ record.localEvents
  indexed : ∀ s ∈ searches, Good N s
  graftEq : l.edits.filterMap FiveSchedule.batch = searches.flatMap Search.jobs
  groups : List Sweep
  sweep : Booked N (reservations record exchange) groups
  query : Covered l.queries (searches.flatMap Search.reads ++ groups.flatMap Sweep.probes)
  out : List (FiveScanOuter.Snapshot Nat Nat Q F)
  outEq : l.outer = out.map FiveScanOuter.Snapshot.task
  outCalls : out.length = record.out.length
  outAxis : ∀ a ∈ out, UniqueIn a.task.xs (List.range N)
  outLink : Chain FiveScanOuter.Step out
  inside : List (FiveScanInner.Snapshot Nat Nat Q F)
  inEq : l.inner = inside.map FiveScanInner.Snapshot.task
  inCalls : inside.length = record.localEvents.length
  inAxis : ∀ a ∈ inside, UniqueIn a.task.xs (List.range N)
  inLink : Chain FiveScanInner.Step inside

structure Counts (N : Nat) (l : Log F Q O) : Prop where
  queries : l.queries.length ≤ 42*N^2
  grafts : FiveBill.touches l.edits ≤ N^2
  factors : adds l.edits ≤ 4*N
  forcedResets : forced l.edits ≤ 3
  scans : l.outer.length + l.inner.length ≤ N
  outer : FiveScanCost.Trace (List.range N) 2 l.outer
  inner : FiveScanCost.Trace (List.range N) 1 l.inner

variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {l : Log F Q O}

theorem counts (h : Schedule g N l) (hg : 0 < g) (space : 32*g ≤ N) : Counts N l := by
  have t := totals hg h.valid
  have cap := reserve_count t h.exchangeOK
  have rank : (reservations h.record h.exchange).length ≤ 4*N := by omega
  have time := t.searches
  unfold calls at time
  have full := congrArg List.length h.eventEq
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at full
  have len : h.searches.length ≤ N := by omega
  obtain ⟨edit,stage⟩ := edits h.tickets
  rw [←h.editEq] at edit stage
  refine ⟨?_,?_,Nat.le_trans edit rank,stage,?_,?_,?_⟩
  · have fit := covered h.query
    rw [List.length_append] at fit
    have bucketCount := Nat.le_trans (reads h.indexed) (Nat.mul_le_mul_right _ len)
    have extra := Nat.le_trans (sweep_count h.sweep)
      (Nat.mul_le_mul_right N (Nat.mul_le_mul_right 8 (Nat.add_le_add_right rank N)))
    rw [Nat.pow_two]
    rw [Nat.mul_left_comm] at bucketCount
    have aux : (4*N + N)*8*N = 40*(N*N) := by
      rw [←Nat.succ_mul,show Nat.succ 4=5 by decide,Nat.mul_right_comm 5 N 8, Nat.mul_assoc (5*8),show 5*8=40 by decide]
    rw [aux] at extra
    omega
  · rw [FiveSchedule.footprint,h.graftEq,Nat.pow_two]
    exact Nat.le_trans (graft h.indexed) (Nat.mul_le_mul_right _ len)
  · rw [h.outEq,h.inEq,List.length_map,List.length_map,h.outCalls,h.inCalls]
    omega
  · rw [h.outEq]
    exact FiveScanOuter.trace h.outAxis h.outLink
  · rw [h.inEq]
    exact FiveScanInner.trace h.inAxis h.inLink

#print axioms reserve_count
#print axioms counts
end PortTrace
