import PortPriceBankPad
import PortPriceBankPlan
import PortPriceBankCursorInit

/-! Full fixed signed price-bank program from the actual post-shear,
post-pivot ABI into the startup of the generic dynamic store. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def program := launch ;;ₚ beginWalk ;;ₚ normalLoop ;;ₚ block resetCursor ;;ₚ launchLoop ;;ₚ pad

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P} (D : Job F P)

omit [Std.IsLinearOrder P] in
theorem fromSeed {y : Ctrl F P} (h : PriceInput D x) (c : Seeded D x y) :
    Sources D y := by
  have hi : 100≤D.coef := by unfold Job.coef;omega
  refine ⟨c.pos,c.zero,fun i a _ => (c.value i a).trans (congrFun h.values i),
    h.regs.move (fun i hi => c.frame _ (by omega)),?_,?_⟩
  · intro j hj
    rw [c.upper _ (by omega) (by omega)]
    exact h.gate j hj
  · intro j hj
    rw [c.upper _ (by omega) (by omega)]
    exact h.kind j hj

omit [Std.IsLinearOrder P] in
theorem bankRate :
    (24*D.u.n+32)+(4*count D.u+15)+normalFee D+1+launchFee D+(16*D.N+6) ≤ 4*D.N^2 := by
  have c := D.cap
  have m := D.m
  have n := D.positive
  have t : count D.u*(8*D.u.m+67) ≤ D.u.n*(8*D.u.n+67) :=
    Nat.mul_le_mul c (by omega)
  have bigger : D.u.n≤D.u.n^2 := Nat.le_self_pow (by decide) _
  have pow : D.N^2=4096*D.u.n^2 := by unfold Job.N; rw [Nat.mul_pow]
  rw [pow]
  unfold normalFee launchFee Job.N
  have q : D.u.n*(8*D.u.n+67) = 8*D.u.n^2+67*D.u.n := by
    rw [Nat.mul_add,Nat.mul_left_comm D.u.n 8,←Nat.pow_two,Nat.mul_comm D.u.n 67]
  rw [q] at t
  omega

theorem verified (h : PriceInput D x) :
    ∃ y, Runs D.sc D.u program x y (4*D.N^2) ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i<51, y.index i=x.index i) ∧ ∀ j<D.N, cell D y j=expected D j := by
  obtain ⟨a,r,seed⟩ := clockBootRun D h
  obtain ⟨b,boot,cur,bfix⟩ := beginRun D (fromSeed D h seed).regs
  have got := frozenSources D (fromSeed D h seed) bfix
  have norm : Normal D x b 0 :=
    ⟨got,cur,empty D,fun i hi => (bfix.i i (.inl hi)).trans (seed.frame _ (by omega)),
      bfix.f.trans seed.mem,bfix.r.trans seed.res⟩
  obtain ⟨c,w,cN⟩ := normalRun D norm
  obtain ⟨d,sr,dR⟩ := resetRun D cN
  obtain ⟨e,root,eR⟩ := launchRun D dR
  obtain ⟨y,padRun',last⟩ := padRun D eR
  have final : Runs D.sc D.u program x y (4*D.N^2) := by
    -- Concatenation is associated on the right in the stated program.
    exact (r.seq (boot.seq (w.seq (sr.seq (root.seq padRun'))))).mono (by
      have rate := bankRate D
      omega)
  exact ⟨y,final,last.field,last.result,last.keep,last.good⟩

#print axioms verified
end PortChart.PriceBank
