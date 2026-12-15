import WordGaugePulsePaid
import WordCPUPhaseCredit

namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind RollKernel
open _root_.WordRAM.Native.PhaseProgram (water water_word_wide)
open WordGlobalWidth (bits small_up)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
variable {b n i initial rank debt B₀ cold pad k : Nat}

def phasePadPoly (a:Recipe .rect (2*k) (4*k+1)) (d A size B₀:Nat):=
  let B:=advanceConst a d A 2 size
  (B₀+B+B).log2+1

theorem continuationPoly (a:Recipe .rect (2*k) (4*k+1)) (d A size:Nat)
    (letters:rank≤n) (init:initial≤B₀*(n+2)^i) (deg:i≤12)
    (sized:phasePadPoly a d A size B₀≤pad) (room:bits cold d n+pad≤b):
    let stepRoom:=advanceConst a d A 2 size*(n+2)^5
    Small b (water rank debt initial stepRoom+stepRoom):=by
  intro stepRoom
  let B:=advanceConst a d A 2 size
  have sz:Small pad (B₀+B+B):=small_up (show Small (phasePadPoly a d A size B₀) (B₀+B+B)
    from Nat.lt_log2_self) sized
  have start:initial≤B₀*(n+2)^12:=init.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) deg))
  have step:stepRoom≤B*(n+2)^11:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have add:initial+stepRoom≤(B₀+B)*(n+2)^(11+1):=by
    rw [Nat.add_mul]
    exact Nat.add_le_add start (step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by decide))))
  have charged:Small (bits cold d n+pad) (water rank debt (initial+stepRoom) stepRoom):=
    water_word_wide letters add step sz (by decide)
  rw [show water rank debt initial stepRoom+stepRoom=water rank debt (initial+stepRoom) stepRoom by
    unfold water;omega]
  exact small_up charged room

#print axioms continuationPoly
end WordRAM.FieldCPU.ContactSeed.Invoice

