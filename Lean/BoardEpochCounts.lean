import PortTrace
import BoardWeakScan

/-! Arbitrary visible-price reductions can be charged without recoding
either the old physical ledger or any of its reservation indices. -/
namespace BoardCalendar
open Lean.Grind PortLedger FiveAdaptive FiveRoundsWork FiveStoreBudget PortTrace
open FiveScanOuter (Chain Span Snapshot)
variable {F Q O : Type} {N g : Nat}
  [Field F] [DecidableEq F] [IntModule Q] [DecidableEq Q] [LE Q] [DecidableLE Q]
structure Flexible (g N : Nat) (l : FiveAdaptive.Log F Q O) where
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
  outLink : Chain FiveScanOuter.Span out
  inside : List (FiveScanInner.Snapshot Nat Nat Q F)
  inEq : l.inner = inside.map FiveScanInner.Snapshot.task
  inCalls : inside.length = record.localEvents.length
  inAxis : ∀ a ∈ inside, UniqueIn a.task.xs (List.range N)
  inLink : Chain FiveScanInner.Step inside



variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {l : FiveAdaptive.Log F Q O}
theorem Flexible.counts (h : Flexible g N l) (hg : 0 < g) (space : 32*g ≤ N) : Counts N l := by
  have t := totals hg h.valid
  have cap := reserve_count t h.exchangeOK
  have rank : (reservations h.record h.exchange).length ≤ 4*N := by omega
  have time := t.searches
  unfold calls at time
  have full := congrArg List.length h.eventEq
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at full
  have len : h.searches.length ≤ N := by omega
  obtain ⟨edit,stage⟩ := PortTrace.edits h.tickets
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
    exact FiveScanOuter.softTrace h.outAxis h.outLink
  · rw [h.inEq]
    exact FiveScanInner.trace h.inAxis h.inLink


omit [DecidableEq Q] [LT Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem Flexible.soften {out : List (Snapshot Nat Nat Q F)}
    (link:Chain FiveScanOuter.Step out) : Chain Span out := by
  induction out with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨FiveScanOuter.one x y link.1,ih link.2⟩

def Flexible.ofSchedule (p:Schedule g N l) : Flexible g N l :=
  ⟨p.record,p.valid,p.exchange,p.exchangeOK,p.edits,p.editEq,p.tickets,p.layout,
    p.searches,p.eventEq,p.indexed,p.graftEq,p.groups,p.sweep,p.query,p.out,
    p.outEq,p.outCalls,p.outAxis,soften p.outLink,p.inside,p.inEq,p.inCalls,p.inAxis,p.inLink⟩

#print axioms Flexible.ofSchedule
#print axioms Flexible.counts
end BoardCalendar

