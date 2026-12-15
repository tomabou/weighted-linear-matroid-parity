import PortOuterDebit
import PortReservation

/-!
Append one observed external scan to an already interleaved paid book.
Earlier scalar reads, sparse edits, and any interior histories are retained.
The tag of the new scan is inserted in its own position rather than
silently borrowing the last (augmentation) search. The clock witnesses
can be reconstructed from history; they need not be present on tape.
-/
namespace PortOuterExtend
open Lean.Grind PortPrefix PortBill PortLedger PortTrace
open PortOuterDebit (put more)
open PortPivotTickets (Table)
open PortBufferStart (idle)
open FiveScanOuter (Snapshot Chain)
open ParityPrice (Lex)

variable {F P V : Type} {m n g N : Nat} {d d' : Record} {e : Event}

structure Growth (g : Nat) (d d' : Record) (e : Event) : Prop where
  valid : Valid g d'
  events : d'.out.map Outside.event=d.out.map Outside.event++[e]
  localEq : d'.localEvents=d.localEvents
  span : names g d≤names g d'
  room : ∀ x, reservations d x ⊆ reservations d' x

theorem Growth.stable (v : Valid g d')
    (newEvent : d'.out.map Outside.event=d.out.map Outside.event++[e])
    (localEq : d'.localEvents=d.localEvents)
    (start : (cuts d.start).length≤(cuts d'.start).length)
    (before : d.inside.length≤d'.inside.length)
    (kids : absorbed d≤absorbed d') (bornMore : created d≤created d')
    (retired : expanded d≤expanded d') (endCuts : (cuts d.last).length≤(cuts d'.last).length) :
    Growth g d d' e := by
  refine ⟨v,newEvent,localEq,by unfold names;omega,?_⟩
  intro x i hi
  simp only [reservations,List.mem_append] at hi ⊢
  rcases hi with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
      (PortReservation.slotsMonotone 0 2 (Nat.add_le_add kids retired) h))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
      (PortReservation.slotsMonotone 1 5 bornMore h))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr
      (PortReservation.slotsMonotone 2 5 retired h)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (PortReservation.slotsMonotone 3 2 before h))))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr (PortReservation.slotsMonotone 5 2 before h))))
  · exact .inl (.inl (.inr (PortReservation.slotsMonotone 6 4 before h)))
  · exact .inl (.inr (PortReservation.slotsMonotone 7 2 endCuts h))
  exact .inr h

theorem Growth.length (h : Growth g d d' e) : d'.out.length=d.out.length+1 := by
  simpa using congrArg List.length h.events

theorem Growth.extend (v : Valid g d') (last : Outside)
    (more : d'.out=d.out++[last]) (same : d'.inside=d.inside)
    (start : d'.start=d.start)
    (endCuts : (cuts d.last).length≤(cuts d'.last).length) :
    Growth g d d' last.event := by
  have l : d'.localEvents=d.localEvents := by rw [Record.localEvents,same];rfl
  apply Growth.stable v (by simp [more]) l (by rw [start];exact Nat.le_refl _) (by rw [same];exact Nat.le_refl _) _ _ _ endCuts <;>
    simp only [expanded,created,absorbed,more,List.flatMap_append,List.length_append,l,same] <;> omega

section
variable [Zero V]

def stamp (V : Type) [Zero V] (e : Event) := {idle V with event := e}

def ins (ss : List (Search V)) (k : Nat) (e : Event) :=
  ss.take k ++ [stamp V e] ++ ss.drop k

theorem emit (ss : List (Search V)) (xs ys : List Event) (e : Event)
    (given : ss.map Search.event=xs++ys) :
    (ins ss xs.length e).map Search.event=xs++[e]++ys := by
  simp only [ins,List.map_append,List.map_take,List.map_drop,given,List.take_left,
    List.drop_left,List.map_cons,List.map_nil]
  rfl

theorem same {α : Type} (ss : List (Search V)) (k : Nat) (e : Event)
    (f : Search V→List α) (empty : f (stamp V e)=[]) :
    (ins ss k e).flatMap f=ss.flatMap f := by
  simp only [ins,List.flatMap_append,List.flatMap_cons,empty,List.flatMap_nil,List.append_nil]
  rw [←List.flatMap_append,List.take_append_drop]

end

section
variable [IntModule V]

theorem good (N : Nat) (e : Event) : Good N (stamp V e) := by
  refine ⟨?_,.nil _⟩
  intro p hp
  change p ∈ [_] at hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨⟨.nil,List.nil_subset _⟩,.nil⟩

theorem indexed {ss : List (Search V)} (k : Nat) (e : Event) (old : ∀ q∈ss, Good N q) :
    ∀ q∈ins ss k e, Good N q := by
  intro q h
  simp only [ins,List.mem_append,List.mem_singleton] at h
  rcases h with (h|rfl)|h
  · exact old q (List.mem_of_mem_take h)
  · exact good N e
  exact old q (List.mem_of_mem_drop h)
end

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    {v : Book F P}

def schedule (h : Table m n v) (grow : Growth (lines m n) h.record d' e)
    (s : Snapshot Nat Nat (Lex P) F) (ss : List (Snapshot Nat Nat (Lex P) F))
    (prev : v.log.outer=ss.map Snapshot.task)
    (axis : ∀ i∈ss++[s],UniqueIn i.task.xs (List.range (physical n)))
    (chain : Chain FiveScanOuter.Step (ss++[s])) : Table m n (put v s) :=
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
    indexed := indexed _ _ h.indexed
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

theorem extend (h : Table m n v) (grow : Growth (lines m n) h.record d' e)
    (s : Snapshot Nat Nat (Lex P) F) (ss : List (Snapshot Nat Nat (Lex P) F))
    (prev : v.log.outer=ss.map Snapshot.task)
    (axis : ∀ i∈ss++[s],UniqueIn i.task.xs (List.range (physical n)))
    (chain : Chain FiveScanOuter.Step (ss++[s])) (ok : Certified m n v) :
    Certified m n (put v s) ∧ Extends v (put v s) ∧ size v<size (put v s) :=
  ⟨⟨⟨schedule h grow s ss prev axis chain⟩,ok.stored⟩,
    (more _ _).1, by rw [(more v s).2]; exact Nat.lt_succ_self _⟩

#print axioms Growth.extend
#print axioms schedule
#print axioms extend
end PortOuterExtend
