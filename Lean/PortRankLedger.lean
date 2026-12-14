import PortStencilNext
import StencilTickRead

/-!
One actual logged edit pays its own append and rotation.  The only
rebuild counter used by the bound is the difference of the linked
prefixes.  The observed tape count (register 9) and the reset bit come
from executing the width guard; neither is an input to the command.
-/
namespace PortRankLedger
open Lean.Grind PortPrefix PortBill FiveStoreBudget PortStencilPortal
open RollCode (Tape pack)
open FiveStore (Store Vec Op initial)
open PhaseMachine (Bill)
open StencilRankLayout (Live)
open RollKernel (Recipe)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {s z : Store F} {u v : Vec F}
  {x y : Tape F} {n m j c deg R k : Nat} {o : Op F} {before after : Book F P}
  {bill : Bill}

structure Added (n : Nat) (before after : Book F P) (s : Store F) (o : Op F) : Prop where
  start : before.initial=after.initial
  edit : after.log.edits=before.log.edits++[o]
  prior : run (FiveBound.width n) (initial before.initial) before.log.edits=some (s,before.resets)

theorem Added.small (h : Added n before after s o) (hn : 0<n) :
    FiveStore.width s<FiveBound.width n :=
  width_bound h.prior (FiveBound.width_pos hn)

theorem Added.result (h : Added n before after s o) (e : tick (FiveBound.width n) s o=some (z,j)) :
    run (FiveBound.width n) (initial after.initial) after.log.edits=some (z,before.resets+j) := by
  rw [←h.start,h.edit]
  exact PortResetLedger.snoc h.prior e

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

theorem Added.resets (h : Added n before after s o) (ok : Certified m n after)
    (e : tick (FiveBound.width n) s o=some (z,j)) : after.resets=before.resets+j := by
  obtain ⟨_,r⟩ := ok.stored
  rw [h.result e] at r
  exact (Prod.mk.inj (Option.some.inj r)).2.symm

variable [Std.IsLinearOrder P] [OrderedAdd P]

def Billed (n : Nat) (before after : Book F P) (bill : Bill) :=
  bill=diff (spent n after) (spent n before) ∨ bill=diff (tab n after) (spent n before)

theorem Added.due (h : Added n before after s o) (ok : Certified m n after)
    (e : tick (FiveBound.width n) s o=some (z,j)) (mode : Billed n before after bill) :
    bill.factors=credit o ∧ bill.rebuilds=j := by
  have r := h.resets ok e
  rcases mode with eq | eq <;> rw [eq] <;>
    change adds after.log.edits-adds before.log.edits=credit o ∧ after.resets-before.resets=j <;>
    simp [h.edit,r,adds]

omit [Field F] [DecidableEq F] in
theorem cost_part (h : bill.factors=credit o ∧ bill.rebuilds=j) (n R c deg : Nat) :
    c*(credit o*(physical n*FiveBound.width n)+j*((physical n)^2+R)) ≤
      cost bill (PortFuel.prices n c deg R) := by
  have margin : c ≤ PortAdaptive.factor c deg n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  rw [PortFuel.scale,←h.1,←h.2]
  apply Nat.mul_le_mul margin
  simp only [cost,Bill.price,rent]
  omega

theorem rate (n : Nat) (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) :
    StencilRepeat.fee a (physical n)^(2*k) ≤ StencilRepeat.coeff a 64^(2*k)*n^(4*k+1) :=
  StencilRepeat.rate a (by decide : 0<64) hn

theorem pay_rank (h : bill.factors=1 ∧ bill.rebuilds=j)
    (hn : 0<n) (hc : 51≤c) (deg : Nat) (a : Recipe .rect (2*k) (4*k+1)) :
    1+StencilTick.fee a (physical n) (FiveBound.width n) j ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  rw [PortFuel.scale]
  have margin : 51 ≤ PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have area : 0<physical n*FiveBound.width n :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0<64) hn) (FiveBound.width_pos hn)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ margin)
  simp only [cost,Bill.price,rent,h.1,h.2,Nat.one_mul,Nat.mul_add j,StencilTick.fee]
  omega

theorem pay_manual (h : bill.rebuilds=1)
    (hn : 0<n) (hc : 2≤c) (deg R : Nat) :
    1+(R+1) ≤ cost bill (PortFuel.prices n c deg R) := by
  rw [PortFuel.scale]
  have margin : 2 ≤ PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have pos : 0<(physical n)^2 := Nat.pow_pos (Nat.mul_pos (by decide : 0<64) hn)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ margin)
  simp only [cost,Bill.price,rent,h,Nat.one_mul]
  omega

omit [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem paid {b : StencilCode.Cmd} {budget : Nat} (ret : Nat)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)
    (e : StencilCode.Runs b x y budget)
    (cap : 1+budget≤cost bill (PortFuel.prices input.n c deg R)) :
    ∃ i, Segment (PortController.step (wrap b ret front back) sc input)
      (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost bill (PortFuel.prices input.n c deg R) := by
  obtain ⟨i,g,l⟩ := call ret sc input ctrl (PortController.program [] ++ front) back e
  exact ⟨i,by simpa only [PortController.step,wrap_eq,List.length_append,PortStencilNext.addr] using g,
    Nat.le_trans l cap⟩

variable (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat)
  (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)

theorem rank (hn : 0<input.n) (hc : 51≤c) (deg : Nat)
    (h : Added input.n before after s (.rank u v)) (ok : Certified input.m input.n after)
    (mode : Billed input.n before after bill)
    (p : Live a.tab s (physical input.n) (FiveBound.width input.n) x)
    (args : StencilRankWrite.Arguments x u v (physical input.n) (FiveBound.width input.n)) :
    ∃ y z j i,
      tick (FiveBound.width input.n) s (.rank u v)=some (z,j) ∧
      run (FiveBound.width input.n) (initial after.initial) after.log.edits=some (z,after.resets) ∧
      Segment (PortController.step (wrap (StencilTick.cmd a) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      Live a.tab z (physical input.n) (FiveBound.width input.n) y ∧
      FiveStore.width z<FiveBound.width input.n ∧
      StencilTickRead.Effect a.tab (physical input.n) (FiveBound.width input.n) j x y := by
  have padded : FiveBound.width input.n ≤ TensorAVZ.middle .rect (64*input.n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*input.n)))
  obtain ⟨y,z,j,e,r,p',l,w⟩ := StencilTickRead.run a padded p (h.small hn) args
  have cap := pay_rank (h.due ok e mode) hn hc deg a
  obtain ⟨i,g,cap'⟩ := paid ret sc input ctrl front back r cap
  exact ⟨y,z,j,i,e,by rw [h.resets ok e];exact h.result e,g,cap',p',l,w⟩

theorem manual (hn : 0<input.n) (hc : 2≤c) (deg : Nat)
    (h : Added input.n before after s .reset) (ok : Certified input.m input.n after)
    (mode : Billed input.n before after bill)
    (p : Live a.tab s (physical input.n) (FiveBound.width input.n) x) :
    ∃ y i,
      run (FiveBound.width input.n) (initial after.initial) after.log.edits=
        some (FiveStore.reset s,after.resets) ∧
      Segment (PortController.step (wrap (StencilTick.flush a) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      Live a.tab (FiveStore.reset s) (physical input.n) (FiveBound.width input.n) y ∧
      StencilRankLayout.Stay a.tab (physical input.n) x y ∧
      StencilTickRead.After a.tab (physical input.n) (FiveBound.width input.n) y := by
  have padded : FiveBound.width input.n ≤ TensorAVZ.middle .rect (64*input.n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*input.n)))
  obtain ⟨y,r,p',l,w⟩ := StencilTickRead.explicit a padded p
  have e : tick (FiveBound.width input.n) s .reset=some (FiveStore.reset s,1) :=
    PortResetLedger.Trigger.tick_eq .manual
  have cap := pay_manual (h.due ok e mode).2 hn hc deg (StencilRepeat.fee a (physical input.n))
  obtain ⟨i,g,cap'⟩ := paid ret sc input ctrl front back r cap
  exact ⟨y,i,by rw [h.resets ok e];exact h.result e,g,cap',p',l,w⟩

#print axioms Added.small
#print axioms Added.result
#print axioms Added.due
#print axioms rate
#print axioms rank
#print axioms manual
end PortRankLedger
