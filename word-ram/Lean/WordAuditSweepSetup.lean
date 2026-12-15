import WordAuditSweepWarm
import WordBootWeightInit
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open WordBootGate (save ownEnv captureAt)
open WordRAM.FieldCPU.DonorScan.Deck (Site)

def regs:List Native.Code:=[.lit .labels 1,.lit .scale (-1),.capture .terms (.reg 19)]
def initialized (H:File b) (N:Nat):=save (save (save H .labels 1) .scale (-1)) .terms N

theorem setup (loc:Site prog b pc regs) (lim:Small b 66) (dim:X.ix 19=N) (sm:Small b N):
    Run C I prog (state C H (pack ctrl X pc))
      (.step (state C (initialized H N) (pack ctrl X (pc+3)))) 5 ∧
      Const (initialized H N).env ∧ atReg (initialized H N).env .terms N:=by
  let σ:=lower b C (pack ctrl X pc)
  have cap:Small b (pc+3):=loc.cap
  have s:Fits b 1:=lim.down (show 1≤66 by decide)
  have t:Fits b (-1):=lim.down (show 1≤66 by decide)
  let V:=save H .labels 1
  let U:=save V .scale (-1)
  have a:=WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (cap.down (show pc≤pc+3 by omega)) (loc.line 0 (show 0<3 by decide)) s
  have d:=WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=V) (dst:=.scale)
    (cap.down (show pc+1≤pc+3 by omega)) (loc.line 1 (show 1<3 by decide)) t
  have e:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.terms) (a:=.reg 19)
    (cap.down (show pc+2≤pc+3 by omega)) (loc.line 2 (show 2<3 by decide))
  have val:labelAt σ (.reg 19)=N:=
    (liftIndex (ctrl:=ctrl) (X:=X) (C:=C) (pc:=pc)
      (lim.down (show 19≤66 by decide)) (by rw [dim];exact sm)).trans dim
  rw [val] at e
  exact ⟨.more a (.more d (.one e)),⟨ownEnv H .labels s,ownEnv V .scale t,lim⟩,one_bound sm⟩

#print axioms setup
end WordAudit.Sweep.Seed
