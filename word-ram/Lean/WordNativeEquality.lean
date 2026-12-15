import WordCPUMixed

/-! Native equality uses both the doubled main coordinate and the sign
of the first differing auxiliary digit. -/
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind
open WordRelative WordRadixTrace WordTags WordPairMachine

set_option maxRecDepth 6500
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false

variable {P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {ls : List Nat} {X : Lex P} {v : Nat→Int} {a z : Int}

theorem Piece.equal (p : Piece sc ls X a v) (small : small32 v ls.reverse)
    (sig : sign z=lexSign v ls.reverse) : (a=0 ∧ z=0) ↔ X=0 := by
  have aux : X.aux=0 ↔ ParityRoute.code v ls=0 := by
    constructor
    · intro h
      have e : (X.aux+X.aux)+(X.aux+X.aux)=(ParityRoute.code v ls) • sc.unitW := p.aux
      have eq : (0:Int) • sc.unitW=(ParityRoute.code v ls) • sc.unitW := by
        rw [IntModule.zero_zsmul,h] at *
        grind
      exact (ParityPriceDigits.inject sc _ _ eq).symm
    · intro h
      have e : (X.aux+X.aux)+(X.aux+X.aux)=(ParityRoute.code v ls) • sc.unitW := p.aux
      rw [h,IntModule.zero_zsmul] at e
      grind
  have main : X.main=0 ↔ a=0 := by
    constructor
    · intro h
      exact (WordSize.Axis.scalar sc).unique (h ▸ p.main) (WordSize.Axis.scalar sc).zero
    · intro h
      have e : X.main+X.main=a • sc.unitW := p.main
      rw [h,IntModule.zero_zsmul] at e
      grind
  have s := sig
  rw [radix_agrees _ _ small,horner_reverse] at s
  have a0 : sign32 (ParityRoute.code v ls)=.eq ↔ ParityRoute.code v ls=0 := by
    unfold sign32
    split <;> simp_all
    split <;> simp_all <;> omega
  have pos := sign_zero (z:=z)
  have eq : z=0 ↔ ParityRoute.code v ls=0 := by
    rw [←pos,s,a0]
  constructor
  · intro ⟨h,k⟩
    have m := main.mpr h
    have n := aux.mpr (eq.mp k)
    cases X with
    | mk a b =>
      change a=0 at m
      change b=0 at n
      subst a
      subst b
      rfl
  · intro h
    have e₁ : X.main=0 := congrArg Lex.main h
    have e₂ : X.aux=0 := congrArg Lex.aux h
    exact ⟨main.mp e₁,eq.mpr (aux.mp e₂)⟩

namespace Equality

def oneExpr := Expr.mul (.reg .scale) (.reg .scale)
def flag (p : Expr) := Expr.test p .zero oneExpr
def branch (p z : Expr) (target : Nat) : Code := .branch (flag p) (flag z) target

theorem evalFlag {b n : Nat} {mem : Mem b} {ρ : Env b} {p : Expr} {v : Int}
    (run : Eval mem ρ p v n) (neg : atReg ρ .scale (-1)) (ok : Small b 1) :
    ∃ c, Eval mem ρ (flag p) (if v=0 then 0 else 1) c ∧ c≤n+4 := by
  by_cases e : v=0
  · subst v
    exact ⟨n+2,by simpa only [flag,ite_true,Nat.add_assoc,show (1:Nat)+1=2 by decide] using Eval.yes (z:=oneExpr) run Eval.zero,by omega⟩
  have fit : Fits b ((-1:Int)*(-1)) := by change Fits b 1; exact nat_fits ok
  have one : Eval mem ρ oneExpr 1 3 := Eval.mul (var_read neg) (var_read neg) fit
  exact ⟨n+4,by simpa only [flag,e,ite_false,Nat.add_assoc,show (3:Nat)+1=4 by decide] using Eval.no (y:=.zero) run e one,by omega⟩

variable {F : Type} [Field F] [DecidableEq F] {b f m n : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {prog : List Code} {p q : Expr} {target : Nat}

theorem step (read : fetch prog σ=branch p q target)
    (scale : atReg H.env .scale (-1)) (base : Small b 1)
    (pEval : Eval H.main H.env p a m) (qEval : Eval H.aux H.env q z n)
    (same : (a=0∧z=0) ↔ X=0) :
    ∃ k, Run C I prog ⟨σ,H⟩
      (.step ⟨if X=0 then go σ target else next σ,H⟩) k ∧ k≤m+n+12 := by
  obtain ⟨v,d,lo⟩ := evalFlag pEval scale base
  obtain ⟨w,e,hi⟩ := evalFlag qEval scale base
  have cond : ((if a=0 then (0:Int) else 1)<0 ∨
      ((if a=0 then (0:Int) else 1)=0 ∧ (if z=0 then (0:Int) else 1)≤0)) ↔ X=0 := by
    rw [←same]
    by_cases u:a=0 <;> by_cases v:z=0 <;> simp [u,v]
  have run := Do.branch (C:=C) (I:=I) (σ:=σ) (H:=H) (target:=target) d e
  unfold chosen at run
  simp only [cond] at run
  refine ⟨v+w+4,.one ?_,by omega⟩
  unfold Tick
  rw [read]
  exact run

#print axioms step
end Equality

#print axioms Piece.equal
end WordRAM.Native
