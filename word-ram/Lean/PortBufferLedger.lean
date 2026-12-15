import PortEditLedger
import StencilBufferIO
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two more linked calls at the same execution prices as PortEditLedger:
an actual single logged cell query, and a logged explicit reset including
reinstallation of all skip links. The observed return value equals the
dense fold of the edit prefix. No scan or reset token is postulated.
-/
namespace PortBufferLedger
open Lean.Grind PortPrefix PortBill FiveStoreBudget PortRankLedger
open StencilRelink (Buffer Frame)
open PortStencilPortal (wrap)
open RollCode (Tape pack)
open FiveStore (Store initial)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open ParityCode ParityRectRun
open PortEditLedger (minimum)

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {x : Tape F}
  {n m i j c k D : Nat} {before after : Book F P} {bill : Bill}
  (a : Recipe .rect (2*k) (4*k+1))

structure Observed (n : Nat) (before after : Book F P) (s : Store F) (i j : Nat) : Prop where
  same : before.initial=after.initial
  edits : before.log.edits=after.log.edits
  outer : before.log.outer=after.log.outer
  inner : before.log.inner=after.log.inner
  read : after.log.queries=before.log.queries++[(i,j)]
  prior : run (FiveBound.width n) (initial before.initial) before.log.edits=some (s,before.resets)

theorem Observed.dense (h : Observed n before after s i j) :
    FiveStore.eval s=after.log.edits.foldl FiveStore.dense after.initial := by
  rw [←h.same,←h.edits]
  simpa only [FiveStore.initial_exact] using FiveStoreBudget.exact_run h.prior

theorem bootPrice (hn : 0<n) (hc : 2097153≤c) (deg : Nat) :
    1+StencilStartup.fee n ≤ PortAdaptive.factor c deg n*n^2 := by
  have cap : 2097153≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have sq : 0<n^2 := Nat.pow_pos hn
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
  unfold StencilStartup.fee
  rw [Nat.mul_pow,show (64:Nat)^2=4096 by decide]
  omega

theorem payRead (hn : 0<n) (hc : minimum a≤c) (deg R : Nat) (h : 0<bill.scan) :
    1+StencilRawRead.cost a.tab (FiveBound.width n) ≤
      cost bill (PortFuel.prices n c deg R) := by
  rw [PortFuel.scale]
  have hi : minimum a ≤ PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have paid : FiveBound.width n ≤ cost bill (rent n R) := by
    have one := Nat.le_mul_of_pos_left (FiveBound.width n) h
    simp only [cost,Bill.price,rent]
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul hi paid)
  have w := FiveBound.width_pos hn
  have extra := Nat.le_mul_of_pos_right (StencilEdit.overhead a.tab) w
  rw [minimum,StencilEdit.factor,Nat.add_mul,Nat.add_mul]
  unfold StencilRawRead.cost StencilRead.cost
  unfold StencilEdit.overhead at *
  omega

theorem payReset (hn : 0<n) (hc : minimum a≤c) (deg : Nat) (h : bill.rebuilds=1) :
    1+StencilBufferIO.fee a (physical n) ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  rw [PortFuel.scale]
  have high : 258≤c := by unfold minimum StencilEdit.factor at hc;omega
  have hi : 258 ≤ PortAdaptive.factor c deg n :=
    Nat.le_trans high (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have pos : 0<(physical n)^2 := Nat.pow_pos (Nat.mul_pos (by decide : 0<64) hn)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hi)
  simp only [cost,Bill.price,rent,h,Nat.one_mul,StencilBufferIO.fee]
  omega

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P]

omit [DecidableEq P] in
theorem Observed.due (h : Observed n before after s i j) (mode : Billed n before after bill) :
    0<bill.scan := by
  rcases mode with eq | eq <;> rw [eq] <;>
    simp only [diff,spent,tab,invoice,visits,h.read,h.outer,h.inner,h.edits,
      List.length_append,List.length_cons,List.length_nil] <;> omega

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Observed.store (h : Observed n before after s i j) (ok : Certified m n after) :
    run (FiveBound.width n) (initial after.initial) after.log.edits=some (s,after.resets) := by
  have prior := h.prior
  rw [h.same,h.edits] at prior
  obtain ⟨_,eq⟩ := ok.stored
  rw [prior] at eq
  rw [prior,(Prod.mk.inj (Option.some.inj eq)).2]

variable (ret : Nat) (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)

theorem read (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (h : Observed input.n before after s (x.ix 20) (x.ix 21)) (ok : Certified input.m input.n after)
    (mode : Billed input.n before after bill)
    (p : Buffer a.tab s (physical input.n) (FiveBound.width input.n) D x)
    (hi : x.ix 20<physical input.n) (hj : x.ix 21<physical input.n) :
    ∃ y l, run (FiveBound.width input.n) (initial after.initial) after.log.edits=some (s,after.resets) ∧
      Segment (PortController.step (wrap (StencilRawRead.cmd a.tab) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) l ∧
      l ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      y.mem 1=(after.log.edits.foldl FiveStore.dense after.initial) (x.ix 20) (x.ix 21) ∧
      Buffer a.tab s (physical input.n) (FiveBound.width input.n) D y ∧ Frame a.tab (physical input.n) D x y := by
  have room : 64*input.n≤64*FiveBound.width input.n*FiveBound.width input.n := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover input.n)
  obtain ⟨y,e,value,q,r⟩ := StencilBufferIO.run p room hi hj
  have cap := payRead a hn hc deg (StencilRepeat.fee a (physical input.n)) (h.due mode)
  obtain ⟨l,g,money⟩ := PortRankLedger.paid ret sc input ctrl front back e cap
  exact ⟨y,l,h.store ok,g,money,by rw [value,h.dense],q,r⟩

theorem flush (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (h : Added input.n before after s .reset) (ok : Certified input.m input.n after)
    (mode : Billed input.n before after bill)
    (p : Buffer a.tab s (physical input.n) (FiveBound.width input.n) D x) :
    ∃ y l, run (FiveBound.width input.n) (initial after.initial) after.log.edits=
        some (FiveStore.reset s,after.resets) ∧
      Segment (PortController.step (wrap (StencilBufferIO.flush a) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) l ∧
      l ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      Buffer a.tab (FiveStore.reset s) (physical input.n) (FiveBound.width input.n) D y ∧
      Frame a.tab (physical input.n) D x y := by
  have padded : FiveBound.width input.n ≤ TensorAVZ.middle .rect (64*input.n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*input.n)))
  obtain ⟨y,e,q,r⟩ := StencilBufferIO.explicit a padded p
  have step : tick (FiveBound.width input.n) s .reset=some (FiveStore.reset s,1) :=
    PortResetLedger.Trigger.tick_eq .manual
  have cap := payReset a hn hc deg (h.due ok step mode).2
  obtain ⟨l,g,money⟩ := PortRankLedger.paid ret sc input ctrl front back e cap
  exact ⟨y,l,by rw [h.resets ok step];exact h.result step,g,money,q,r⟩

#print axioms Observed.dense
#print axioms Observed.due
#print axioms bootPrice
#print axioms read
#print axioms flush
end PortBufferLedger
