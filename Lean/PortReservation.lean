import PortPivotTickets

/-!
The exchange may be determined late, after a long prefix of search
events. Enlarge its reserved row/column list, preserve every earlier
debit, and book a physical pivot queue using the actual disjoint labels.
No unused-rank premise is needed if the exchange was previously empty.
-/
namespace PortReservation
open Lean.Grind PortTrace PortBill PortPrefix PortLedger
open PortPivotTickets (Available Table main)
open PortPivotSeries (Legal book)
open StencilPivotQueue (Pairs)
open FiveStore (Store eval)

def transaction (xs : Pairs) : Exchange := ⟨xs.map Prod.fst,xs.map Prod.snd⟩

def Disjoint (limit : Nat) (xs : Pairs) :=
  UniqueIn (xs.map Prod.fst++xs.map Prod.snd) (List.range limit)

theorem balanced {g : Nat} {d : Record} {xs : Pairs} (h : Disjoint (names g d) xs) :
    Balanced g d (transaction xs) := ⟨by simp [transaction],h⟩

theorem slotsMonotone {i j : Nat} (tag w : Nat) (more : i≤j) :
    slots tag i w ⊆ slots tag j w := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨row,lane⟩ := FiveScan.inside.mp hp
  exact List.mem_map.mpr ⟨p,FiveScan.inside.mpr
    ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp row) more),lane⟩,rfl⟩

theorem pool {x y : Exchange} (d : Record) (more : x.rows.length≤y.rows.length) :
    reservations d x ⊆ reservations d y := by
  intro i hi
  simp only [reservations,List.mem_append] at hi ⊢
  rcases hi with (((((h|h)|h)|h)|h)|h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (slotsMonotone 4 3 more h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem absent {x : Exchange} (d : Record) (old : x.rows.length=0) (i : Nat) :
    main i ∉ reservations d x := by
  simp [main,reservations,old,slots,FiveScan.grid]

theorem keys {a b : List Ticket} (N : Nat) (more : a ⊆ b) :
    sweepKeys N a ⊆ sweepKeys N b := by
  intro t ht
  obtain ⟨s,l⟩ := FiveScan.inside.mp ht
  exact FiveScan.inside.mpr ⟨(List.mem_append.mp s).elim
    (fun z => List.mem_append_left _ (more z)) (List.mem_append_right _),l⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] {s : Store F} {v : Book F P} {m n : Nat} {xs : Pairs}

def enlarge (h : Table m n v) (x : Exchange) (ok : Balanced (lines m n) h.record x)
    (more : h.exchange.rows.length≤x.rows.length) : Table m n v :=
  let lim := pool h.record more
  {h with
    exchange := x
    exchangeOK := ok
    tickets := ⟨h.tickets.1,List.Subset.trans h.tickets.2.1 lim,h.tickets.2.2⟩
    sweep := ⟨h.sweep.once,List.Subset.trans h.sweep.localKey (keys _ lim),h.sweep.coords⟩}

def install (h : Table m n v) (old : h.exchange.rows.length=0)
    (labels : Disjoint (names (lines m n) h.record) xs) : Table m n v :=
  enlarge h (transaction xs) (balanced labels) (by rw [old];exact Nat.zero_le _)

theorem available (h : Table m n v) (old : h.exchange.rows.length=0)
    (labels : Disjoint (names (lines m n) h.record) xs) :
    Available (install h old labels) xs.length := by
  refine ⟨?_,?_⟩
  · change xs.length≤(xs.map Prod.fst).length
    simp
  intro i _ mem
  exact absent h.record old i (h.tickets.2.1 mem)

theorem certified (h : Table m n v) (old : h.exchange.rows.length=0)
    (labels : Disjoint (names (lines m n) h.record) xs)
    (prior : PortPivotBook.held n v s) (good : Legal (physical n) (eval s) xs) :
    Certified m n (book n v s xs) :=
  PortPivotTickets.series _ (available h old labels) prior good

theorem initial (m n : Nat) {M : FiveStore.Mat F} (labels : Disjoint (2*lines m n) xs)
    (good : Legal (physical n) M xs) :
    Certified m n (book n (PortBufferStart.blank (P:=P) M) (FiveStore.initial M) xs) := by
  refine certified (PortBufferStart.schedule m n M) rfl ?_ rfl ?_
  · simpa [PortBufferStart.schedule,PortBufferStart.record,names,cuts,created,Record.localEvents,
      history] using labels
  rw [FiveStore.initial_exact]
  exact good

#print axioms enlarge
#print axioms available
#print axioms certified
#print axioms initial
end PortReservation
