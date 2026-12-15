import WordFieldDonorLoopStep
import WordGaugeClassArmed

/-! Freeze the actual dense donor index before the numeric pivot.
The archive consumes the resulting one-based token; token zero is
reserved for the separately proved old-retained-key path. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt captured ownEnv)

set_option maxRecDepth 8200
set_option maxHeartbeats 1900000

def incrementDonor : Expr := .add (.reg .tj) Equality.oneExpr
def stampCode : List Code := [.capture .tj (.reg 32),.compute false .tj incrementDonor]

structure StampAt (pr : List Code) (p : Nat) : Prop where
  read : pr.getD p (.ordinary .abort)=.capture .tj (.reg 32)
  write : pr.getD (p+1) (.ordinary .abort)=.compute false .tj incrementDonor

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f p d : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {prog : List Code}

theorem stampNative (loc : StampAt prog p) (fit : Small b (p+1)) (safe : Small b (d+1))
    (ref : labelAt σ (.reg 32)=d) (neg : atReg H.env .scale (-1)) :
    Run C I prog (atPC σ H p) (.step (atPC σ (save H .tj (d+1:Nat)) (p+2))) 10 ∧
      atReg (save H .tj (d+1:Nat)).env .tj (d+1:Nat) := by
  let A := save H .tj (d:Int)
  have read := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (fit.down (show p≤p+1 by omega)) loc.read
  rw [ref] at read
  have stored : atReg A.env .tj d := ownEnv H .tj (nat_fits (safe.down (by omega)))
  have negA : atReg A.env .scale (-1) := one_saved (j:=.tj) (k:=d) neg (by decide)
  have one : Eval A.main A.env Equality.oneExpr 1 3 :=
    .mul (var_read negA) (var_read negA) (nat_fits (safe.down (show 1≤d+1 by omega)))
  have e : Eval A.main A.env incrementDonor ((d:Int)+1) 5 :=
    .add (var_read stored) one (nat_fits safe)
  have write := GaugeRelocated.computeAt (C:=C) (I:=I) (σ:=σ) fit loc.write e (nat_fits safe)
  have saved : save A .tj ((d:Int)+1)=save H .tj (d+1:Nat) := by
    unfold A save bind
    congr 1
    funext q
    by_cases h:q=.tj <;> simp [h]
  rw [saved] at write
  exact ⟨.more read (.one write),ownEnv H .tj (nat_fits safe)⟩

#print axioms stampNative
end WordRAM.FieldCPU.DonorScan
