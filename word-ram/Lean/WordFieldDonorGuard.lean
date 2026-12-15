import WordBootAuxCPU
import PortChartGaugeProbe

/-! Mask and finite-field zero checking after the native equal-price
branch. Each exit preserves the full data, index and price banks. -/
namespace WordRAM.FieldCPU.DonorGuard
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordBootAuxCPU (atPC leAt jumpAt inst)
open PortGauge.Seek (Query Window)
set_option maxHeartbeats 1200000

def code (p yes no : Nat) : List Code :=
  [.ordinary (.le (.reg 31) (.reg 28) (p+2)),.ordinary (.jump (p+3)),
   .ordinary (.le (.reg 28) (.reg 31) no),.ordinary (.iszero (.reg 1) no),.ordinary (.jump yes)]

structure Placed (pr : List Code) (p yes no : Nat) : Prop where
  atCode : ∀ j<5, pr.getD (p+j) (.ordinary .abort) = (code p yes no).getD j (.ordinary .abort)

variable {F : Type} [Field F] [DecidableEq F] {b f p yes no : Nat}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {σ : State b f} {H : File b}

def value (C : Codec F f) (σ : State b f) := C.dec (σ.data (idx b 1))

theorem native (lay : Placed prog p yes no) (fit : Small b (p+4)) :
    ∃ k, Run C I prog (atPC σ H p)
      (.step (atPC σ H (if labelAt σ (.reg 31)≠labelAt σ (.reg 28) ∧ value C σ≠0
        then yes else no))) k ∧ k≤4 := by
  let a:=labelAt σ (.reg 31)
  let c:=labelAt σ (.reg 28)
  have room (i : Nat) (h : i≤4) : Small b (p+i) := fit.down (by omega)
  have z : Tick C I prog (atPC σ H (p+3))
      (.step (atPC σ H (if value C σ=0 then no else p+4))) 1 := by
    apply inst (R:=.step _) (room 3 (by decide)) (lay.atCode 3 (by decide))
    change Next.step (if value C σ=0 then go (go σ (p+3)) no else next (go σ (p+3)))=_
    simp only [next,go,idx_eq (room 3 (by decide)),show p+3+1=p+4 by omega]
    split <;> rfl
  have yes' := jumpAt (C:=C) (I:=I) (H:=H) (σ:=σ)
    (room 4 (by decide)) (lay.atCode 4 (by decide))
  have iff0 : ∃ k, Run C I prog (atPC σ H (p+3))
      (.step (atPC σ H (if value C σ≠0 then yes else no))) k ∧ k≤2 := by
    by_cases e:value C σ=0
    · simp only [e,ite_true] at z
      exact ⟨1,by simpa [e] using Run.one z,by decide⟩
    · simp only [e,ite_false] at z
      exact ⟨2,by simpa [e] using Run.more z (.one yes'),by decide⟩
  obtain ⟨k,r,kLe⟩:=iff0
  have t0 := leAt (C:=C) (I:=I) (H:=H) (σ:=σ)
    (show Small b p from fit.down (by omega)) (lay.atCode 0 (by decide))
  change Tick C I prog (atPC σ H p) (.step (atPC σ H (if a≤c then p+2 else p+1))) 1 at t0
  change ∃ k, Run C I prog (atPC σ H p)
    (.step (atPC σ H (if a≠c ∧ value C σ≠0 then yes else no))) k ∧ k≤4
  by_cases le:a≤c
  · rw [ite_eq_left le] at t0
    have t2 := leAt (C:=C) (I:=I) (H:=H) (σ:=σ)
      (room 2 (by decide)) (lay.atCode 2 (by decide))
    change Tick C I prog (atPC σ H (p+2)) (.step (atPC σ H (if c≤a then no else p+3))) 1 at t2
    by_cases ge:c≤a
    · have eq:a=c := Nat.le_antisymm le ge
      rw [ite_eq_left ge] at t2
      exact ⟨2,by simpa [eq] using Run.more t0 (.one t2),by decide⟩
    · have off:a≠c := by omega
      rw [ite_eq_right ge] at t2
      exact ⟨1+(1+k),by simpa [off] using Run.more t0 (.more t2 r),by omega⟩
  · have off:a≠c := by omega
    rw [ite_eq_right le] at t0
    have t1 := jumpAt (C:=C) (I:=I) (H:=H) (σ:=σ) (room 1 (by decide)) (lay.atCode 1 (by decide))
    exact ⟨1+(1+k),by simpa [off] using Run.more t0 (.more t1 r),by omega⟩

#print axioms native
end WordRAM.FieldCPU.DonorGuard
