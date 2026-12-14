import PortPivotLocal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The very same physical pivot as a dispatch transition at the tariff
of its actual transcript increment. There are no ad-hoc vector, cost
or step-success inputs; the zero branch is billed as one cell probe.
-/
namespace PortPivotSteps
open Lean.Grind PortPrefix PortBill PortPivotBook PortPivotLocal
open PortDispatchSteps (Transition)
open PortRankLedger (Billed)
open PortPivotProducer (front body)
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)
open StencilRelink (Buffer Frame)
open StencilPivotBuild (factor firstFee)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {x : Tape F}
  {k n D c d r : Nat} {v : Book F P} {bill : Bill}
  (a : Recipe .rect (2*k) (4*k+1))

theorem payRank (hc : factor a.tab≤c) (g : bill.factors=1) (deg R : Nat) :
    factor a.tab*(physical n*width n)≤cost bill (PortFuel.prices n c deg R) := by
  have high : factor a.tab≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  rw [PortFuel.scale]
  apply Nat.mul_le_mul high
  simp only [cost,rent,Bill.price,g,Nat.one_mul]
  omega

theorem payProbe (hn : 0<n) (hc : factor a.tab≤c) (g : 0<bill.scan) (deg R : Nat) :
    firstFee a.tab (width n)+1≤cost bill (PortFuel.prices n c deg R) := by
  have high : factor a.tab≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have low : width n≤cost bill (rent n R) := by
    have := Nat.le_mul_of_pos_left (width n) g
    simp only [cost,rent,Bill.price]
    omega
  rw [PortFuel.scale]
  apply Nat.le_trans _ (Nat.mul_le_mul high low)
  have := StencilPivotBuild.chargedRead a.tab (FiveBound.width_pos hn)
  rw [firstFee,factor,Nat.mul_assoc]
  omega

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P]

omit [DecidableEq P] in
theorem rankBill (h : eval s d r≠0) (mode : Billed n v (record n v s d r) bill) :
    bill.factors=1 := by
  rcases mode with eq | eq <;> rw [eq] <;>
    change FiveStoreBudget.adds (record n v s d r).log.edits-
      FiveStoreBudget.adds v.log.edits=1 <;>
    simp [record,h,FiveStoreBudget.adds,FivePivot.op,FiveStoreBudget.credit]

variable (reject ret : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P)
  (pre back : Program) (deg : Nat)

omit [DecidableEq P] in
theorem transition (hc : factor a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n) (h : held u.n v s)
    (mode : Billed u.n v (record u.n v s (x.ix 22) (x.ix 23)) bill) :
    Transition a ret (front a.tab reject pre) back sc u c deg v
      (record u.n v s (x.ix 22) (x.ix 23)) bill (pack ctrl x (addr pre))
      (post a.tab u.n D reject ret s ctrl x) := by
  by_cases e : eval s (x.ix 22) (x.ix 23)=0
  · obtain ⟨y,j,g,l,val,q,f⟩ := PortPivotProducer.rejectZero reject sc u ctrl pre a ret back b hd hr e
    have seen := observed h e
    have hn : 0<u.n := by unfold physical at hd;omega
    refine .probe seen hd hr e g (Nat.le_trans l (payProbe a hn hc (seen.due mode) deg _)) ?_
    rw [post,exit,if_pos e,still _ e]
    exact ⟨y,rfl,q,f,fun _ => val⟩
  obtain ⟨y,j,g,l,q⟩ := PortPivotProducer.run reject sc u ctrl pre a ret back b hd hr e
  have call : PortStoreABI.Call u.n D s v (record u.n v s (x.ix 22) (x.ix 23)) y (y.ix 17) := by
    rw [q.tag]
    exact PortStoreABI.Call.edit (added h e) (.rank q.args)
  refine Transition.direct g (Nat.le_trans l (payRank a hc (rankBill e mode) deg _)) q.buffer call ?_
  intro z returned
  obtain ⟨w,r,p,f,_⟩ := returned
  have saved := stored h (x.ix 22) (x.ix 23)
  unfold held at saved
  rw [saved] at r
  have eq := (Prod.mk.inj (Option.some.inj r)).1
  subst w
  rw [post,exit,if_neg e]
  exact ⟨z,rfl,p,q.frame.trans f,fun g => False.elim (e g)⟩

theorem execute (hc : factor a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n) (h : held u.n v s)
    (schedule : Nonempty (PortTrace.Schedule (lines u.m u.n) (physical u.n)
      (record u.n v s (x.ix 22) (x.ix 23)).log))
    (mode : Billed u.n v (record u.n v s (x.ix 22) (x.ix 23)) bill) :
    ∃ z j, Segment (PortController.step (body a reject ret pre back) sc u)
      (pack ctrl x (addr pre)) z j ∧
      j≤cost bill (PortFuel.prices u.n (PortDispatchSteps.total a c) deg
        (PortDispatchLedger.kernel a u.n)) ∧ post a.tab u.n D reject ret s ctrl x z := by
  have hn : 0<u.n := by unfold physical at hd;omega
  exact (transition a reject ret sc u ctrl pre back deg hc b hd hr h mode).realize hn
    (certified h schedule) (grows _ _ _ _ _).1 mode

#print axioms payRank
#print axioms payProbe
#print axioms rankBill
#print axioms transition
#print axioms execute
end PortPivotSteps
