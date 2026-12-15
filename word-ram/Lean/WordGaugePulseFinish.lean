import WordGaugePulseCost
import WordCPUWholeProgram

namespace WordBootComputedArm
open Lean.Grind WordRAM Native Ordinary ParityCode
open WordRelative.Source
open RollKernel (Recipe)
open WordRAM.FieldCPU.ContactSeed.Invoice (coldBill coldFactor budget roundScale coldSmall coldPower phasePower)
open WordRAM.FieldCPU.Restart (outgoing)
open WordAudit.Clock.Agenda.Send.High (time)
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {k b f:Nat} {F P:Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {C:Codec F f} {I:InputROM b f} {prog:List Code}

def fullFactor (a:Recipe .rect (2*k) (4*k+1)) (d A:Nat):=
  2*max (coldFactor a.tab*2) (roundScale a d A 2)

def entryLimb (a:Recipe .rect (2*k) (4*k+1)) (d A:Nat)
    (C:Codec F f) (I:InputROM b f) (prog:List Code) (sc:Scalars P) (u:Input F P):Prop:=
  ∃L:WholeProgram a.tab C I prog sc u (time a A u.n+budget a d u.n+outgoing a.tab u),
    ∀ok:Good a.tab sc u (boot a.tab sc u), ∃s p,Run C I prog (cold C I) (.step s) p ∧
      L.input (seed ok).x s ∧ p+L.credit (seed ok).x≤coldBill a.tab u

theorem allCases {T:TensorBlocks.Table} {rate start c h:Nat} (full:Full u)
    (base:5≤c)
    (cost:0<u.n → start^(2*k)≤(c*max 1 u.m)^(2*k)*u.n^(5*k+1))
    (basic:u.Legal → 6*(u.m/2)+6≤start ∧ WordBootLoading.prior u+3≤start)
    (period:u.Legal → rate^(2*k)≤h^(2*k)*u.n^(5*k+1))
    (zero:u.m=0 → Run C I prog (cold C I) (.finish (some [])) 5)
    (odd:u.m%2=1 → Run C I prog (cold C I) (.finish none) (6*(u.m/2)+6))
    (pair:u.m=2 → ∃ans p,Run C I prog (cold C I) (.finish ans) p ∧ reveal ans=two sc u ∧
      p≤WordBootLoading.prior u+3)
    (large:u.Legal → u.m%2=0 → 4≤u.m → ∃L:WholeProgram T C I prog sc u rate,
        ∀ok:Good T sc u (boot T sc u), ∃s p,Run C I prog (cold C I) (.step s) p ∧
          L.input (seed ok).x s ∧ p+L.credit (seed ok).x≤start):
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ u.right (reveal o) ∧
      p^(2*k)≤(2*max c h*max 1 u.m)^(2*k)*(max 1 u.n)^(5*k+1):=by
  have twice (x y:Nat):x≤2*max x y:=(le_max_left x y).trans (Nat.le_mul_of_pos_left _ (by decide))
  have coeff:c≤2*max c h:=twice _ _
  by_cases z:u.m=0
  · refine ⟨some [],5,zero z,WordRelative.Source.empty z,?_⟩
    have five:5≤2*max c h*max 1 u.m:=by
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by omega : 0<max 1 u.m))
      exact base.trans coeff
    exact (Nat.pow_le_pow_left five _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have leg:=WordRelative.Source.legal full z
  have hn:0<u.n:=Nat.lt_of_lt_of_le leg.1 leg.2.1
  rw [max_eq_right (show 1≤u.n from hn)]
  have bootPower:=cost hn
  obtain ⟨oB,pB⟩:=basic leg
  have paid {p:Nat} (t:p≤start):
      p^(2*k)≤(2*max c h*max 1 u.m)^(2*k)*u.n^(5*k+1):=by
    exact ((Nat.pow_le_pow_left t _).trans bootPower).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ coeff) _))
  by_cases flip:u.m%2=1
  · exact ⟨none,_,odd flip,WordRelative.Source.odd flip,paid oB⟩
  by_cases tw:u.m=2
  · obtain ⟨ans,p,run,answer,le⟩:=pair tw
    refine ⟨ans,p,run,?_,paid (le.trans pB)⟩
    rw [answer]
    exact (twoPath sc leg tw).2
  obtain ⟨L,load⟩:=large leg (by omega) (by omega)
  have pay:WholeProgram.Loading L start:=by
    refine ⟨fun h=>False.elim (z h),fun h=>False.elim (flip h),fun h=>False.elim (tw h),?_⟩
    exact fun _ _=>load
  exact L.wordPower full pay bootPower (period leg)

theorem finishCore (a:Recipe .rect (2*k) (4*k+1)) (d A:Nat) (hk:0<k) (full:Full u)
    (zero:u.m=0 → Run C I prog (cold C I) (.finish (some [])) 5)
    (odd:u.m%2=1 → Run C I prog (cold C I) (.finish none) (6*(u.m/2)+6))
    (pair:u.m=2 → ∃ans p,Run C I prog (cold C I) (.finish ans) p ∧ reveal ans=two sc u ∧
      p≤WordBootLoading.prior u+3)
    (large:u.Legal → u.m%2=0 → 4≤u.m → entryLimb a d A C I prog sc u):
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ u.right (reveal o) ∧
      p^(2*k)≤(fullFactor a d A*max 1 u.m)^(2*k)*(max 1 u.n)^(5*k+1):=by
  have seed:5≤coldFactor a.tab:=Nat.le_trans (by decide:5≤500000000)
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have base:5≤coldFactor a.tab*2:=seed.trans (Nat.le_mul_of_pos_right _ (by decide:0<2))
  exact allCases (T:=a.tab) (sc:=sc) (k:=k) (start:=coldBill a.tab u) (rate:=time a A u.n+budget a d u.n+outgoing a.tab u)
    (h:=roundScale a d A 2) full base (coldPower (u:=u) a.tab k)
    (fun l=>(coldSmall a.tab (u:=u) (Nat.lt_of_lt_of_le l.1 l.2.1) l.2.1).2)
    (phasePower (u:=u) a d A hk) zero odd pair large

#print axioms finishCore
end WordBootComputedArm

