import BoardEpochCounts
import PortOuterCalendar
import PortEpochAccount

namespace BoardCalendar.Flexible
open Lean.Grind PortPrefix PortBill PortLedger PortTrace
open PortOuterDebit (put more)
open PortOuterExtend (Growth ins emit same)
open PortOuterCalendar (tasks)
open FiveScanOuter (Snapshot Chain)
open ParityPrice (Lex)
open ParityCode (Scalars)
variable {F P : Type} {m n g N : Nat} {d d' : Record} {e : Event}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : Book F P} {sc : Scalars P}
set_option linter.unusedSectionVars false

abbrev Ledger (m n : Nat) (v : Book F P) :=
  Flexible (lines m n) (physical n) v.log

theorem account (h : Ledger m n v) (hm : 0<m) (le : m≤n)
    (stored : ∃ t, FiveStoreBudget.run (FiveBound.width n) (FiveStore.initial v.initial)
      v.log.edits = some (t,v.resets)) : PortEpoch.Account n v := by
  obtain ⟨g,room⟩ := PortBill.dimensions hm le
  exact ⟨h.counts g room,stored⟩

def schedule (h : Ledger m n v) (grow : Growth (lines m n) h.record d' e)
    (s : Snapshot Nat Nat (Lex P) F) (ss : List (Snapshot Nat Nat (Lex P) F))
    (prev : v.log.outer=ss.map Snapshot.task)
    (axis : ∀ i∈ss++[s],UniqueIn i.task.xs (List.range (physical n)))
    (chain : Chain FiveScanOuter.Span (ss++[s])) : Ledger m n (put v s) :=
  let k := (h.record.out.map Outside.event).length
  let lim := grow.room h.exchange
  {h with
    record := d'
    valid := grow.valid
    exchangeOK := ⟨h.exchangeOK.1,h.exchangeOK.2.1,List.Subset.trans h.exchangeOK.2.2
      (List.range_subset.mpr grow.span)⟩
    tickets := ⟨h.tickets.1,List.Subset.trans h.tickets.2.1 lim,h.tickets.2.2⟩
    searches := ins h.searches k e
    eventEq := by
      rw [grow.events,grow.localEq,List.append_assoc (_++[_]) _ _]
      exact emit h.searches _ _ e (by rw [h.eventEq,List.append_assoc])
    indexed := PortOuterExtend.indexed _ _ h.indexed
    graftEq := by rw [same _ _ _ _ rfl];exact h.graftEq
    sweep := ⟨h.sweep.once,List.Subset.trans h.sweep.localKey
      (PortReservation.keys _ lim),h.sweep.coords⟩
    query := by rw [same _ _ _ _ rfl];exact h.query
    out := ss++[s]
    outEq := by change v.log.outer++[s.task]=_;rw [prev,List.map_append];rfl
    outCalls := by
      have eq := congrArg List.length (prev.symm.trans h.outEq)
      rw [List.length_map,List.length_map,h.outCalls] at eq
      simp [grow.length,eq]
    outAxis := axis
    outLink := chain
    inCalls := by rw [grow.localEq];exact h.inCalls}

def ofWeak (h : Ledger m n v) (grow : Growth (lines m n) h.record d e)
    (xs : List (Sample F P)) (z : Sample F P)
    (prev : v.log.outer=tasks xs)
    (axis : Sample.Within (physical n) (xs++[z]))
    (history : Chain (Sample.NextWeak sc) (xs++[z])) : Ledger m n (put v z.shot) :=
  schedule h grow z.shot (xs.map Sample.shot) prev
    (by simpa only [PortLedger.UniqueIn,List.map_append,List.map_cons,List.map_nil] using Sample.scope axis)
    (by simpa only [List.map_append,List.map_cons,List.map_nil] using
      Sample.weakChain history)

theorem append (h : Ledger m n v) (grow : Growth (lines m n) h.record d e)
    (xs : List (Sample F P)) (z : Sample F P)
    (prev : v.log.outer=tasks xs)
    (axis : Sample.Within (physical n) (xs++[z]))
    (history : Chain (Sample.NextWeak sc) (xs++[z])) (ok : PortEpoch.Account n v) (hm : 0<m) (le : m≤n) :
    PortEpoch.Account n (put v z.shot) ∧ Extends v (put v z.shot) ∧ size v<size (put v z.shot) ∧
      (put v z.shot).log.outer=tasks (xs++[z]) ∧
      FiveScanCost.total (put v z.shot).log.outer ≤ 2*physical n*physical n+(xs.length+1) := by
  have eq : (put v z.shot).log.outer=tasks (xs++[z]) := by
    simp only [put,prev,tasks,List.map_append,List.map_cons,List.map_nil]
  refine ⟨account (ofWeak h grow xs z prev axis history) hm le ok.stored,
    (PortOuterDebit.more v _).1,?_,eq,?_⟩
  · rw [(PortOuterDebit.more v z.shot).2]
    exact Nat.lt_succ_self _
  rw [eq]
  simpa only [tasks,List.length_append,List.length_cons,List.length_nil] using
    (Sample.weakTrack axis history).2.2


#print axioms account
#print axioms ofWeak
#print axioms append
end BoardCalendar.Flexible
