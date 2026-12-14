import PortPriceBankScratch
import PortPriceBankPaint
import PortPriceBankSpec

/-! Charge and prove an ordinary price write after resolving its input
addresses. The logical result is the true post-augmentation signed
price pair, not just a pair of unconstrained scalar outputs. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode
open ParityPrice (Lex)
open ParityPriceDigits (count)

def oneOrdinary := ordinaryShift ;;ₚ orient ;;ₚ paint

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x : Ctrl F P} (D : Job F P)

structure Ordinary (x : Ctrl F P) (j : Nat) : Prop where
  slot : Slots x (D.bank+4*j)
  zero : x.index 2=0
  zvalue : x.value 4=0
  now : read x (regs 0)=eventTime D
  prev : read x (ptrs 52 53)=pairPrice D.x j
  anchor : read x (ptrs 58 59)=pairPrice D.x (count D.u+gate D.u j)
  bound52 : 16≤x.index 52
  bound53 : 16≤x.index 53
  bound59 : 16≤x.index 59
  kind : x.index 62=D.kind j
  flip : x.index 64=2
  s1 : (¬x.index 72≤x.index 2) ↔ j=D.d.line
  s2 : (¬x.index 73≤x.index 2) ↔ j=D.d.line

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem move_eq {j : Nat} (p : Ordinary D x j) :
    moving x=shift D.u D.x (eventTime D) j := by
  unfold moving shift started gap
  simp only [p.prev,p.anchor,p.now,p.kind,kind_live D]
  all_goals
    have eq {T : Type} (q : Prop) (a b : T) (l r : Decidable q) :
        @ite T q l a b = @ite T q r a b := by
      rw [Subsingleton.elim l r]
    exact eq _ _ _ _ _

structure Committed (x y : Ctrl F P) (addr : Nat) (p q : Lex P) : Prop where
  index : y.index=x.index
  field : y.field=x.field
  res : y.result=x.result
  clock : read y (regs 0)=read x (regs 0)
  zero : y.value 4=x.value 4
  main : y.value addr=p.main
  aux : y.value (addr+1)=p.aux
  otherMain : y.value (addr+2)=q.main
  otherAux : y.value (addr+3)=q.aux
  preserve : ∀ i, 16≤i → i<addr ∨ addr+4≤i → y.value i=x.value i

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem ordinary_run {j : Nat} (h : j<count D.u) (p : Ordinary D x j) :
    ∃ y, Runs D.sc D.u oneOrdinary x y 26 ∧
      Committed x y (D.bank+4*j) (resumeH D.u D.sc D.x D.d (2*j))
        (resumeH D.u D.sc D.x D.d (2*j+1)) := by
  obtain ⟨s,run,shifted,sr⟩ := shift_run (sc:=D.sc) (u:=D.u) p.zero p.bound53 p.bound59
  obtain ⟨z,rot,fr,ordered⟩ := orient_run (sc:=D.sc) (u:=D.u) (x:=s)
    (by rw [sr.ix];exact p.bound52) (by rw [sr.ix];exact p.bound53)
  have fixed := sr.trans fr
  have t : Slots z (D.bank+4*j) := ⟨by rw [fixed.ix,p.slot.a0],
    by rw [fixed.ix,p.slot.a1],by rw [fixed.ix,p.slot.b0],by rw [fixed.ix,p.slot.b1]⟩
  have low : 16≤D.bank+4*j := by unfold Job.bank;omega
  obtain ⟨y,pub,w⟩ := paintRun (sc:=D.sc) (u:=D.u) t low (fixed.zero.trans p.zvalue)
  have old : read s (ptrs 52 53)=pairPrice D.x j := by
    apply ParityPrice.ext
    · change s.value (s.index 52)=_
      rw [sr.ix,sr.stable _ (Nat.le_trans (by decide) p.bound52)];exact congrArg Lex.main p.prev
    · change s.value (s.index 53)=_
      rw [sr.ix,sr.stable _ (Nat.le_trans (by decide) p.bound53)];exact congrArg Lex.aux p.prev
  rw [sr.ix,p.kind,p.flip,old,shifted,move_eq D p] at ordered
  have fl : decide (¬z.index 72≤z.index 2)=decide (j=D.d.line) := by simp only [fixed.ix,p.s1]
  have fr' : decide (¬z.index 73≤z.index 2)=decide (j=D.d.line) := by simp only [fixed.ix,p.s2]
  rw [fl,fr'] at w
  have spec := ordinary_ok D h
  have o : Painted z y (D.bank+4*j)
      (resumeH D.u D.sc D.x D.d (2*j)) (resumeH D.u D.sc D.x D.d (2*j+1)) := by
    rw [←spec.1,←spec.2]
    unfold ordinaryPair
    by_cases yes : 2≤D.kind j
    · rw [ite_eq_left yes] at ordered ⊢; rw [ordered.1,ordered.2] at w; exact w
    · rw [ite_eq_right yes] at ordered ⊢; rw [ordered.1,ordered.2] at w; exact w
  refine ⟨y,run.seq (rot.seq pub),⟨o.ix.trans fixed.ix,o.field.trans fixed.mem,o.result.trans fixed.res,
    ?_,(o.keep 4 (.inl (by omega))).trans fixed.zero,o.a0,o.a1,o.b0,o.b1,?_⟩⟩
  · refine (ParityPrice.ext ?_ ?_).trans fixed.clock
    · exact o.keep 0 (.inl (by omega))
    · exact o.keep 1 (.inl (by omega))
  · intro i hi hj
    exact (o.keep i hj).trans (fixed.stable i (by omega))

#print axioms ordinary_run
end PortChart.PriceBank
