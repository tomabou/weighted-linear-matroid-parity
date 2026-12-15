import WordGaugeUnary
import WordAuditPairRepack
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.Native.Low32 WordRAM.FieldCPU
open WordRAM.FieldCPU.DonorScan.Deck (Site fetchAdd exportNat save_eq twice)
open WordBootCursor (write write_read)
open WordBootAuxCPU (atPC)
open WordBootGate (save)
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n pc r i:Nat} {X:Tape F} {ctrl:Ctrl F P} {H:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}

def output (pc r:Nat) (e:Expr):List Native.Code:=
  [.ordinary (.lit (.reg r) 0)]++fetchAdd r e (pc+1)

theorem patch (sr:Small b r) (pc i:Nat) (C:Codec F f) (ctrl:Ctrl F P) (X:Tape F):
    write (lower b C (pack ctrl X pc)) r i=lower b C (pack ctrl (setI X r i) pc):=by
  unfold write lower pack setI
  congr 1
  funext j
  simp only [ParityMachine.put]
  by_cases a:j=idx b r
  · subst j;simp [idx_eq sr]
  have d:j.val≠r:=fun e=>a (Fin.ext (e.trans (idx_eq sr).symm))
  simp [a,d]

theorem single (site:Site prog b pc (output pc r e)) (c:Const H.env) (sr:Small b r)
    (ev:Reads H.main H.env e n):
    ∃j,Run C I prog (state C H (pack ctrl X pc))
       (.step (state C (save H .hit 0) (pack ctrl (setI X r n) (pc+6)))) j ∧
      j≤9+load e+13*n:=by
  obtain ⟨u,a,l⟩:=ev
  have sm:Small b n:=a.fits
  let σ:=lower b C (pack ctrl X pc)
  have t:=WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (pr:=prog) (pc:=pc) (r:=r) (z:=0)
    (site.cap.down (by omega)) (site.line 0 (show 0<6 by decide))
  have z:=exportNat (C:=C) (I:=I) (σ:=write σ r 0) (i:=0) site.right c.neg
    (write_read σ r small_zero) a (by simpa using sm)
  rw [twice,Nat.zero_add] at z
  unfold σ at z t
  rw [patch sr pc n] at z
  exact ⟨1+(u+2+(6+13*n)),.more t z,by omega⟩

#print axioms single
end WordAudit.Schur
