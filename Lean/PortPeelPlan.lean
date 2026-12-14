import PortRoute
import PortPeelSalary

/-!
Reserve and charge a transaction by its logical cardinality. Actual
matrix labels can be recycled into arbitrary physical slots: the lane
numbers do not redirect a pivot lookup. A unique matching on the initial
board determines exactly the order used by the peel program, and every
changing pivot guard is proved for that order. The same bound supplies
space for the active arrays, degrees, and two-word output queue.
-/
namespace PortPeelPlan
open Lean.Grind PortLedger PortPrefix PortBill PortTrace
open PortPivotSeries (book Legal)
open PortPivotTickets (Table Available)
open PortRoute (Open)
open PortRankLedger (Billed)
open StencilPivotQueue (Pairs)
open FiveStore (Store Mat eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)

variable {g L m n k : Nat} {d : Record}

def ordinals (L : Nat) : Exchange := ⟨List.range L,(List.range L).map (fun i => L+i)⟩

theorem balanced (h : 2*L ≤ names g d) :
    Balanced g d (ordinals L) := by
  unfold Balanced ordinals
  simp only [List.length_map, List.length_range, true_and]
  rw [←List.range_add]
  exact ⟨List.nodup_range,List.range_subset.mpr (by omega)⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] {v : Book F P} {s : Store F}
  {xs : Pairs} {R C : List Nat} {f : Nat → Nat}

theorem reserve (h : Table m n v) (old : h.exchange.rows.length=0)
    (size : 2*xs.length≤names (lines m n) h.record) : Open m n v xs := by
  refine ⟨PortReservation.enlarge h _ (balanced size)
    (by rw [old]; exact Nat.zero_le _),?_,?_⟩
  · change xs.length≤(List.range xs.length).length
    simp
  intro i _ hit
  exact PortReservation.absent h.record old i (h.tickets.2.1 hit)

theorem capacity (hm : 0<m) (le : m≤n) (h : Table m n v)
    (size : 2*L≤names (lines m n) h.record) :
    5*L+1≤2*physical n ∧ L≤18*n ∧ L≤physical n := by
  obtain ⟨pos,bound⟩ := PortBill.dimensions hm le
  have upper := (PortLedger.totals pos h.valid).liveNames
  unfold physical at *
  omega

structure Plan (m n : Nat) (v : Book F P) (s : Store F) (R C : List Nat)
    (xs : Pairs) (probes : Nat) : Prop where
  answer : PortForcedMatch.solve (eval s) R C=some (xs,probes)
  probesBound : probes≤3*R.length^2
  rows : (xs.map Prod.fst).Perm R
  cols : (xs.map Prod.snd).Perm C
  slots : 5*R.length+1≤2*physical n
  length : xs.length=R.length
  limit : xs.length≤physical n
  equal : C.length=R.length
  legal : Legal (physical n) (eval s) xs
  openLane : Open m n v xs

theorem prepare (hm : 0<m) (le : m≤n) (h : Table m n v)
    (old : h.exchange.rows.length=0)
    (size : 2*R.length≤names (lines m n) h.record)
    (live : UniqueIn (R++C) (List.range (physical n)))
    (unique : ParityNonzero.Only (eval s) R C f) :
    ∃ xs probes, Plan m n v s R C xs probes := by
  obtain ⟨slots,_,limit⟩ := capacity hm le h size
  obtain ⟨xs,p,answer,perm,time,legal⟩ :=
    PortPivotPeel.exact live.1 unique
      (fun _ hi => List.mem_range.mp (live.2 hi))
  have rc := (PortForcedMatch.begin live.1 unique).paired
  have len : xs.length=R.length := by simpa using perm.length_eq
  have rows : (xs.map Prod.fst).Perm R := by simpa [Function.comp_def] using perm.map Prod.fst
  have cols : (xs.map Prod.snd).Perm C := by
    apply List.Perm.trans _ rc.symm
    simpa [Function.comp_def] using perm.map Prod.snd
  exact ⟨xs,p,answer,time,rows,cols,slots,len,by omega,
    by simpa using rc.length_eq,legal,reserve h old (by omega)⟩

theorem logical (hm : 0<m) (le : m≤n) (h : Table m n v)
    (old : h.exchange.rows.length=0)
    (live : UniqueIn (R++C) (List.range (names (lines m n) h.record)))
    (unique : ParityNonzero.Only (eval s) R C f) :
    ∃ xs probes, Plan m n v s R C xs probes := by
  have len : C.length=R.length := by
    simpa using (PortForcedMatch.begin live.1 unique).paired.length_eq
  have size := PortLedger.placed live
  rw [List.length_append,List.length_range,len] at size
  obtain ⟨pos,bound⟩ := PortBill.dimensions hm le
  have upper := (PortLedger.totals pos h.valid).liveNames
  exact prepare hm le h old (by omega)
    ⟨live.1,List.Subset.trans live.2 (List.range_subset.mpr (by omega))⟩ unique

variable [Std.IsLinearOrder P] [OrderedAdd P] {q c : Nat} {bill : Bill}

theorem Plan.salary (p : Plan m n v s R C xs q)
    (a : Recipe .rect (2*k) (4*k+1)) (deg : Nat) (hn : 0<n)
    (hc : PortPeelSalary.minimum a.tab≤c)
    (mode : Billed n v (book n v s xs) bill)
    (work : R≠[] ∨ bill=diff (tab n (book n v s xs)) (spent n v)) :
    PortPeelSalary.fee a.tab (physical n) (width n) R.length ≤
      cost bill (PortFuel.prices n c deg (PortDispatchLedger.kernel a n)) := by
  rw [←p.length]
  apply PortPeelSalary.paid a deg hn hc p.limit p.legal mode
  exact work.imp_left (fun h => List.length_pos_iff.mp (by rw [p.length];exact List.length_pos_iff.mpr h))

#print axioms balanced
#print axioms reserve
#print axioms capacity
#print axioms prepare
#print axioms logical
#print axioms Plan.salary
end PortPeelPlan
