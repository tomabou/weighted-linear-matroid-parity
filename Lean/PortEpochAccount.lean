import PortEpochPrice

/-!
One prefix account. For later epochs allow the actual trace property
(including downward corrections proved via Span), not necessarily the
stronger Step for hidden labels. No time or total price field.
-/
namespace PortEpoch
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

structure Account (n : Nat) (v : Book F P) : Prop where
  counts : PortTrace.Counts (physical n) v.log
  stored : ∃ t, FiveStoreBudget.run (width n) (FiveStore.initial v.initial) v.log.edits =
    some (t,v.resets)

theorem Account.ofCertified (hm : 0<m) (le : m≤n) (ok : Certified m n v) : Account n v := by
  obtain ⟨hist⟩ := ok.schedule
  obtain ⟨g,room⟩ := PortBill.dimensions hm le
  exact ⟨PortTrace.counts hist g room,ok.stored⟩

theorem Account.bound (h : Account n v) (hn : 0<n) : (tab n v).LE (ceiling n) := by
  obtain ⟨_,ht⟩ := h.stored
  exact PortBill.bill hn h.counts (FiveStoreBudget.initial_bound ht)

theorem Account.spentBound (h : Account n v) (hn : 0<n) : (spent n v).LE (ceiling n) := by
  obtain ⟨b,c,d,e⟩ := h.bound hn
  exact ⟨Nat.le_trans (PortPrefix.below n v).1 b,c,d,e⟩

theorem Account.progress (hn : 0 < n) (a : Account n v) (b : Account n w) (h : Extends v w) :
    (spent n v).LE (spent n w) ∧
    (size v < size w → (spent n v).scan < (spent n w).scan) := by
  obtain ⟨t,u⟩ := a.stored
  obtain ⟨t',u'⟩ := b.stored
  rw [h.same] at u
  have resets := resets_more h.edits u u'
  have factors : adds v.log.edits ≤ adds w.log.edits := sum_more _ h.edits
  have jobs : FiveBill.touches v.log.edits ≤ FiveBill.touches w.log.edits := sum_more _ h.edits
  have out : total v.log.outer ≤ total w.log.outer := sum_more _ h.outer
  have inn : total v.log.inner ≤ total w.log.inner := sum_more _ h.inner
  have pth : paths v.log.outer + paths v.log.inner ≤ paths w.log.outer + paths w.log.inner :=
    Nat.add_le_add (sum_more _ h.outer) (sum_more _ h.inner)
  have read := h.reads.length_le
  have edit := h.edits.length_le
  have o := h.outer.length_le
  have i := h.inner.length_le
  have c := Nat.add_le_add o i
  have count := Nat.mul_le_mul_left (physical n) c
  have positive : 0 < physical n := Nat.mul_pos (by decide) hn
  refine ⟨⟨?_,factors,resets,pth⟩,?_⟩
  · simp only [spent,tab,invoice,visits]
    omega
  · intro growth
    unfold size at growth
    by_cases rise : v.log.outer.length + v.log.inner.length <
        w.log.outer.length + w.log.inner.length
    · have strictly := Nat.mul_lt_mul_of_pos_left rise positive
      simp only [spent,tab,invoice,visits]
      omega
    · simp only [spent,tab,invoice,visits]
      omega


/-- Closing the last dynamic flush and charging all post-gauge flushes
uses at most this many rectangular-equivalent reset slots. -/
theorem Account.resets (h : Account n v) (hn : 0<n) {g : Nat}
    (post : g*width n ≤ 3*physical n) :
    v.resets+g ≤ resetLimit n+3*physical n/width n := by
  have base : v.resets ≤ resetLimit n := (h.bound hn).2.2.1
  exact Nat.add_le_add base ((Nat.le_div_iff_mul_le (FiveBound.width_pos hn)).mpr post)

open PortScanTariff (packet pops)
theorem scanPrice (a : Recipe .rect (2*K) (4*K+1)) (n fuel deg B : Nat)
    (z : FiveScan.Task Nat Nat (Lex P) F) (hn : 0<n) (room : PortScanTariff.price a.tab B≤fuel)
    (debit : diff (spent n w) (spent n v) =
      (⟨physical n+FiveScan.reads z,0,0,FiveIndexCost.allowance z⟩ : Bill)) :
    B*(physical n+pops z)*packet a.tab n+FiveIndexCost.allowance z ≤
      cost (diff (spent n w) (spent n v)) (tariff a fuel deg n) := by
  rw [debit,PortScanTariff.actual]
  have cap : PortScanTariff.price a.tab B ≤ PortDispatchSteps.total a fuel := by
    unfold PortDispatchSteps.total
    omega
  exact PortScanTariff.pay a.tab hn cap deg (kernel a n)
    ⟨physical n+FiveScan.reads z,0,0,FiveIndexCost.allowance z⟩ (Nat.le_refl _)

theorem bothRails (a : Recipe .rect (2*K) (4*K+1)) (n fuel deg B : Nat) (v : Book F P)
    (z : FiveScanOuter.Snapshot Nat Nat (Lex P) F) (hn : 0<n)
    (room : PortScanTariff.price a.tab B≤fuel) :
    let r := B*(physical n+pops z.task)*packet a.tab n+FiveIndexCost.allowance z.task
    r ≤ cost (diff (spent n (PortOuterDebit.put v z)) (spent n v)) (tariff a fuel deg n) ∧
    r ≤ cost (diff (spent n (PortScanTariff.inner v z.task)) (spent n v)) (tariff a fuel deg n) :=
  ⟨scanPrice a n fuel deg B z.task hn room (PortOuterDebit.debit v z n),
    scanPrice a n fuel deg B z.task hn room (PortScanTariff.debit v z.task n)⟩

theorem booked {b d : Bill} (h : b.LE d) (r : Bill) :
    cost b r+cost (diff d b) r ≤ cost d r := by
  rw [←PortMicro.additive]
  apply monotone
  simp only [Bill.LE,diff,Bill.add] at *
  omega

#print axioms Account.ofCertified
#print axioms Account.progress
#print axioms Account.resets
#print axioms bothRails
#print axioms booked
end PortEpoch
