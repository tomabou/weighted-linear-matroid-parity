import WordAuditBindRegain
import WordClockTemplateAll
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} {shift:Nat}


variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open Pane (address)

open WordRAM.FieldCPU (Start)
open WordRAM.FieldCPU.Arena (Shown pinned liftTape)
open WordAudit.Foreign.Weave (OnHeader)
open RollCode (Tape pack)
open StencilPort (header)
open StencilRelink (Buffer)

variable {tab:TensorBlocks.Table} {X:Tape F} {ctrl:Ctrl F P} {v:Input F P}
  {S:FiveStore.Store F} {w m:Nat} {γ:State b f}


open FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (preserveAt stays)

theorem Pre.move (p:Pre h D N α β δ σ) (same:∀i,Small b i→preserveAt D N i→index τ i=index σ i)
    (data:τ.data=σ.data) (out:τ.out=σ.out)
    (front:40<h) (off:h+5≤D) (fit:Small b (D+60*N)):
    Pre h D N α β δ τ:=by
  refine ⟨⟨?_,?_⟩,?_,?_,data.trans p.data,out.trans p.out⟩
  · intro i l r
    refine (same i (fit.down (by omega)) ?_).trans (p.last.row i l r)
    unfold preserveAt stays FieldCPU.Repair.Reseat.SeedStage.Full.startAt
    omega
  · intro i l
    refine (same _ (fit.down (by omega)) ?_).trans (p.last.copy i l)
    unfold preserveAt stays
    omega
  · intro i l
    have:=range l
    refine (same _ (fit.down (by omega)) ?_).trans (p.held i l)
    unfold preserveAt stays FieldCPU.Repair.Reseat.SeedStage.Full.startAt
    omega
  intro i sm q
  refine (same _ sm ?_).trans (p.frame i sm q)
  unfold protectedAt at q
  unfold preserveAt stays FieldCPU.Repair.Reseat.SeedStage.Full.startAt
  omega

theorem Closed.high (c:Closed σ τ δ α D N) (front:40<D)
    (i:Nat) (sm:Small b i) (l:D+14*N≤i):index τ i=index σ i:=
  c.keep _ sm (by unfold Deck.away;omega) (by unfold low;omega) (by omega)

theorem Closed.root (c:Closed σ τ δ α D N) (front:40<D) (fit:Small b D):
    index τ 27=index σ 27 ∧ index τ 8=index σ 8:=by
  constructor<;>exact c.keep _ (fit.down (by omega)) (by unfold Deck.away;decide)
     (by unfold low;decide) (by omega)

#print axioms Pre.move
end WordAudit.Clock.Bind
