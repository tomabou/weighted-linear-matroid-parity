import PortSnoc
import PortPivotSeries
import PortPivotSteps

/-!
Automatic post-book certification for a single checked pivot or an
entire legal transaction. The latter uses just lane zero of the main
transaction reservations. No post-book schedule is supplied.
-/
namespace PortPivotTickets
open Lean.Grind PortTrace PortBill PortPrefix
open PortPivotBook (held record)
open PortPivotSeries (Legal book)
open FiveStore (Store Mat eval)
open StencilPivotQueue (Pairs)
open PortLedger (Record)

def main (i : Nat) : Ticket := (4,i,0)

theorem reserved {d : Record} {x : Exchange} {i : Nat} (room : i<x.rows.length) :
    main i∈reservations d x := by
  have a : main i∈slots 4 x.rows.length 3 :=
    List.mem_map.mpr ⟨(i,0),FiveScan.inside.mpr ⟨List.mem_range.mpr room,
      List.mem_range.mpr (show 0<3 by decide)⟩,rfl⟩
  unfold reservations
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr a))))

theorem swept {d : Record} {x : Exchange} {i N : Nat} (room : i<x.rows.length) :
    (main i,0)∈sweepKeys N (reservations d x) :=
  FiveScan.inside.mpr ⟨List.mem_append_left _ (reserved room),List.mem_range.mpr (show 0<8 by decide)⟩

theorem different (k : Nat) : ((List.range k).map main).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e => ne (congrArg (fun t : Ticket => t.2.1) e))
    List.nodup_range

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {v : Book F P}
  {m n j d r k : Nat} {xs : Pairs}

omit [DecidableEq F] in
theorem ranks (A : Mat F) (xs : Pairs) :
    ∀ o∈PortPivotSeries.edits A xs, FiveStoreBudget.credit o=1 := by
  induction xs generalizing A with
  | nil => simp [PortPivotSeries.edits]
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    intro o hx
    rcases List.mem_cons.mp hx with rfl | h
    · rfl
    exact ih _ o h

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

abbrev Table (m n : Nat) (v : Book F P) :=
  Schedule (lines m n) (physical n) v.log

structure Available (h : Table m n v) (k : Nat) : Prop where
  room : k≤h.exchange.rows.length
  free : ∀ i<k, main i∉h.edits.flatMap rankSlot

theorem unique {h : Table m n v} (openLane : Available h k) :
    (h.edits.flatMap rankSlot++(List.range k).map main).Nodup := by
  refine List.nodup_append.mpr ⟨h.tickets.1,different k,?_⟩
  intro a old b hb eq
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hb
  exact openLane.free i (List.mem_range.mp mem) (eq ▸ old)

theorem tickets {h : Table m n v} (openLane : Available h k) :
    (List.range k).map main ⊆ reservations h.record h.exchange := by
  intro _ hx
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
  exact reserved (Nat.lt_of_lt_of_le (List.mem_range.mp mem) openLane.room)

def batch (h : Table m n v) (xs : Pairs) (A : Mat F) (openLane : Available h xs.length) :
    Schedule (lines m n) (physical n) {v.log with
      edits:=v.log.edits++PortPivotSeries.edits A xs} :=
  PortSnoc.ranks h _ _ (ranks A xs)
    (by rw [(PortPivotSeries.length A xs).1,List.length_map,List.length_range])
    (unique openLane) (tickets openLane)

theorem series (h : Table m n v) (openLane : Available h xs.length)
    (prior : held n v s) (good : Legal (physical n) (eval s) xs) :
    Certified m n (book n v s xs) := by
  apply PortPivotSeries.certified prior
  rw [PortPivotSeries.ledger n v good]
  exact ⟨batch h xs _ openLane⟩

theorem checked (h : Table m n v) (prior : held n v s)
    (room : j<h.exchange.rows.length)
    (available : main j∉h.edits.flatMap rankSlot)
    (probe : (main j,0)∉h.groups.map Sweep.key)
    (bound : r<physical n) :
    Certified m n (record n v s d r) := by
  apply PortPivotBook.certified prior
  unfold record
  split
  · exact ⟨PortSnoc.probe h _ d r probe (swept room) bound⟩
  exact ⟨PortSnoc.rank h (FivePivot.op (eval s) d r) _ rfl available (reserved room)⟩

#print axioms reserved
#print axioms batch
#print axioms series
#print axioms checked
end PortPivotTickets
