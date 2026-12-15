import WordFieldDonorClass

/-! Short-circuit donor decision: a rejected mask or zero entry never
consults price classes. Thus class correctness is needed only inside
the actual cut, where the centered-price equality is valid. -/
namespace WordRAM.FieldCPU.DonorClass
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortGauge.Seek (Query)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 8200
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false

def decideCode (p yes no : Nat) : List Code :=
  DonorGuard.code p (p+5) no++priceCode yes no

structure Decision (prog : List Code) (p yes no : Nat) : Prop where
  guard : DonorGuard.Placed prog p (p+5) no
  price : Placed prog (p+5) yes no

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {b f p yes no n i j x : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {prog : List Code} {r : Nat→Nat} {q : Query P} {S : FiveStore.Store F}

theorem decideNative (lay : Decision prog p yes no) (fit : Small b (p+8)) (one : Small b 1)
    (neg : atReg H.env .scale (-1)) (bank : atReg H.env .seen 22)
    (rank : WordRAM.GaugeRelocated.Ranks H.main n r)
    (donor : labelAt σ (.reg 32)=i) (tip : labelAt σ (.reg 25)=j)
    (hi : i<n) (hj : j<n)
    (mask : labelAt σ (.reg 31)≠labelAt σ (.reg 28) ↔ q.mask x=true)
    (probe : DonorGuard.value C σ=q.probe S x)
    (same : q.mask x=true → (r i=r j ↔ q.target=q.score x)) :
    ∃ Y k,Run C I prog (atPC σ H p)
      (.step (atPC σ Y (if q.hit S x then yes else no))) k ∧ k≤35 ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧
      (∀r,r≠.outer→r≠.inner→Y.env r=H.env r) := by
  obtain ⟨h,g,fee⟩ := DonorGuard.native (C:=C) (I:=I) (σ:=σ) (H:=H)
    lay.guard (fit.down (by omega))
  by_cases accept : labelAt σ (.reg 31)≠labelAt σ (.reg 28) ∧ DonorGuard.value C σ≠0
  · rw [ite_eq_left accept] at g
    have on:=mask.mp accept.1
    have nz : q.probe S x≠0 := probe ▸ accept.2
    have e : r i=r j ↔ q.target-q.score x=0 := (same on).trans (by grind only)
    have hit : q.hit S x=true ↔ q.target-q.score x=0 := by
      simp only [Query.hit,Bool.and_eq_true,decide_eq_true_eq,on,true_and]
      grind only
    obtain ⟨k,c,kLe⟩ := compare (C:=C) (I:=I) (σ:=σ) lay.price
      (show Small b (p+5+3) from by simpa only [Nat.add_assoc] using fit)
      one neg bank rank donor tip hi hj e
    refine ⟨receive σ H,h+k,g.append (by simpa only [hit] using c),by omega,rfl,rfl,?_,?_,?_⟩
    · simpa [receive,WordBootGate.save,atReg,bind] using neg
    · simpa [receive,WordBootGate.save,atReg,bind] using bank
    intro r a b
    simp [receive,WordBootGate.save,bind,a,b]
  · rw [ite_eq_right accept] at g
    have miss : q.hit S x=false := by
      rw [Bool.eq_false_iff]
      intro hit
      simp only [Query.hit,Bool.and_eq_true,decide_eq_true_eq] at hit
      exact accept ⟨mask.mpr hit.1.1,probe.symm ▸ hit.2⟩
    exact ⟨H,h,by simpa only [miss,Bool.false_eq_true,ite_false] using g,by omega,rfl,rfl,neg,bank,fun _ _ _=>rfl⟩

#print axioms decideNative
end WordRAM.FieldCPU.DonorClass
