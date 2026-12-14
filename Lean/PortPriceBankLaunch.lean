import PortPriceBankOrdinary

/-! Actual constant-cost launch-pair publication; its left sign records
whether that original launch row survived the two pivots. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent SinglePortStart ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def cpTime : List Atom := [.addW (.reg 2) (.reg 0) (.reg 4),.addW (.reg 3) (.reg 1) (.reg 4)]
def oneLaunch := block cpTime ;;ₚ orient ;;ₚ paint

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P} (D : Job F P)

structure Launch (x : Ctrl F P) (i : Nat) : Prop where
  slot : Slots x (D.bank+4*(count D.u+i))
  zvalue : x.value 4=0
  now : read x (regs 0)=eventTime D
  prev : read x (ptrs 52 53)=pairPrice D.x (count D.u+i)
  bound52 : 16≤x.index 52
  bound53 : 16≤x.index 53
  kind : x.index 62=1
  flip : x.index 64=2
  s1 : (¬x.index 72≤x.index 2) ↔ i≠D.d.top ∧ i≠D.d.mate
  s2 : x.index 73≤x.index 2

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] in
theorem copied (sc : Scalars P) (h : x.value 4=0) :
    Frame x (after sc x cpTime) ∧ read (after sc x cpTime) (regs 2)=read x (regs 0) := by
  refine ⟨⟨rfl,rfl,rfl,?_,rfl,rfl⟩,?_⟩
  · intro i hi
    simp [cpTime,after,act,setV,put,Adr.atReg,show i≠2 by omega,show i≠3 by omega]
  · apply ParityPrice.ext <;> simp [cpTime,after,act,setV,put,read,regs,Adr.atReg,h,
      AddCommMonoid.add_zero]

omit [Std.IsLinearOrder P] in
theorem launch_write {i : Nat} (h : i<D.u.m) (p : Launch D x i) :
    ∃ y, Runs D.sc D.u oneLaunch x y 16 ∧
      Committed x y (D.bank+4*(count D.u+i)) (resumeH D.u D.sc D.x D.d (root D.u i))
        (resumeH D.u D.sc D.x D.d (root D.u i+1)) := by
  let s := after D.sc x cpTime
  have ⟨sr,t⟩ := copied D.sc p.zvalue
  change Frame x s at sr
  change read s (regs 2)=_ at t
  obtain ⟨z,rot,fr,order⟩ := orient_run (sc:=D.sc) (u:=D.u) (x:=s)
    (by rw [sr.ix]; exact p.bound52) (by rw [sr.ix]; exact p.bound53)
  have fixed := sr.trans fr
  have tslot : Slots z (D.bank+4*(count D.u+i)) := ⟨by rw [fixed.ix,p.slot.a0],
    by rw [fixed.ix,p.slot.a1],by rw [fixed.ix,p.slot.b0],by rw [fixed.ix,p.slot.b1]⟩
  have low : 16≤D.bank+4*(count D.u+i) := by unfold Job.bank;omega
  obtain ⟨y,pub,w⟩ := paintRun (sc:=D.sc) (u:=D.u) tslot low (fixed.zero.trans p.zvalue)
  have old : read s (ptrs 52 53)=pairPrice D.x (count D.u+i) := by
    apply ParityPrice.ext
    · change s.value (s.index 52)=_
      rw [sr.ix,sr.stable _ (Nat.le_trans (by decide) p.bound52)];exact congrArg Lex.main p.prev
    · change s.value (s.index 53)=_
      rw [sr.ix,sr.stable _ (Nat.le_trans (by decide) p.bound53)];exact congrArg Lex.aux p.prev
  rw [sr.ix,p.kind,p.flip,ite_eq_right (by decide : ¬2≤1),old,t,p.now] at order
  have fl : decide (¬z.index 72≤z.index 2)=decide (i≠D.d.top ∧ i≠D.d.mate) := by
    simp only [fixed.ix,p.s1]
  have fr' : decide (¬z.index 73≤z.index 2)=false := by simp [fixed.ix,p.s2]
  rw [fl,fr',order.1,order.2] at w
  have spec := launch_ok D h
  have out : Painted z y (D.bank+4*(count D.u+i))
      (resumeH D.u D.sc D.x D.d (root D.u i))
      (resumeH D.u D.sc D.x D.d (root D.u i+1)) := by
    rw [←spec.1,←spec.2]; exact w
  refine ⟨y,(straight D.sc D.u x cpTime).seq (rot.seq pub),
    ⟨out.ix.trans fixed.ix,out.field.trans fixed.mem,out.result.trans fixed.res,
      ?_,(out.keep 4 (.inl (by omega))).trans fixed.zero,out.a0,out.a1,out.b0,out.b1,?_⟩⟩
  · exact (ParityPrice.ext (out.keep 0 (.inl (by omega))) (out.keep 1 (.inl (by omega)))).trans fixed.clock
  · intro k hk hj
    exact (out.keep k hj).trans (fixed.stable k (by omega))

#print axioms launch_write
end PortChart.PriceBank
