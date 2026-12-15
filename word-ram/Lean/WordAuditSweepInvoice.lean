import WordAuditSweepSource
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}
open PortChart.Exit.Sweeper (Cue)
open StencilRelink (Buffer Frame)
open FieldCPU (Start env)
open StencilShearOne (fee cmd)
variable {S T:FiveStore.Store F} {tab:TensorBlocks.Table} {q:Cue}
  {w ret:Nat} {u:Input F P} {sc:Scalars P} {weights:Ix b→Word b}
open WordAudit.Pairs.Build (at8)
variable {stop:Nat}
open ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper (Visit Pass)
open WordAudit.Schur (field)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {s y z:Frontline F P} {book:Books P}
  {name:Nat→Nat} {xs:List Nat} {a top:Nat}

def wage (tab:TensorBlocks.Table) (w N:Nat):=
  12000+195*(2*N).log2+2*(StencilShearLoop.factor tab*w)

theorem eachBound (pos:0<w):
    each tab w N≤6000+195*(2*N).log2+2*(StencilShearLoop.factor tab*w):=by
  have g:=StencilShearLoop.charged tab 1 pos
  unfold StencilShearLoop.count StencilShearLoop.fee StencilShearOne.bodyFee at g
  rw [Nat.one_mul,Nat.succ_mul,Nat.one_mul] at g
  have m:load remaining+16+load (select axis)+5+
      (load donor+load stem+load target+9)+load sideAt+12+3*43≤6000:=by decide
  unfold each visitCost hotCost preparation Flat.Trie.costAt
  omega

theorem invoice (N:Nat) (pos:0<w) (m:j≤N):
    tariff tab w N j≤300+N*wage tab w N:=by
  have a:=eachBound (tab:=tab) (N:=N) pos
  have h:load remaining+5+3+109≤300:=by decide
  have d:Forest.rate+88+153≤6000:=by decide
  have t:Forest.rate+88+153+each tab w N≤wage tab w N:=by unfold wage;omega
  have l:=Nat.mul_le_mul_left N t
  simp only [Nat.mul_add] at l
  have y:=Nat.mul_le_mul_right (each tab w N) m
  unfold tariff Forest.charge Forest.bill limit
  omega

#print axioms invoice
end WordAudit.Sweep
