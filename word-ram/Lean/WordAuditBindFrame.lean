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


open WordRAM.Native.Low32.Deck (Result Given Colors)


def Kept (h D N i:Nat):=protectedAt h D N i ∨ (35≤i ∧ i≤40) ∨
    (D+11*N≤i ∧ i<D+14*N) ∨ (D+59*N≤i ∧ i<D+60*N)

structure GridFrame (h D N:Nat) (β σ:State b f):Prop where
  keep:∀i,Small b i→Kept h D N i→index σ i=index β i
  data:σ.data=β.data
  out:σ.out=β.out

theorem fromGrid (head:40<h) (start:h≤D) (cap:Small b (D+60*N))
    (sk:Saved (index δ) (index α))
    (q:∀i,Small b i→protectedAt h D N i→index α i=index δ i)
    (dat:α.data=δ.data) (ans:α.out=δ.out)
    (orig:Result α β D N shift r name)
    (p:GridFrame h D N β σ):Pre h D N α β δ σ:=by
  refine ⟨⟨?_,?_⟩,?_,?_,p.data.trans (orig.data.trans dat),p.out.trans (orig.output.trans ans)⟩
  · intro i l m
    exact p.keep _ (cap.down (by omega)) (by unfold Kept;omega)
  · intro i m
    exact p.keep _ (cap.down (by omega)) (by unfold Kept;omega)
  · intro i l
    have:=range l
    have s:=cap.down (show slot i≤D+60*N by omega)
    rw [p.keep _ s (by unfold Kept;omega),orig.same _ s (by unfold Deck.Clear Deck.away;omega)]
    exact sk i l
  intro i sm a
  rw [p.keep _ sm (.inl a),orig.same _ sm
    (by unfold protectedAt at a;unfold Deck.Clear Deck.away;omega)]
  exact q _ sm a

#print axioms fromGrid
end WordAudit.Clock.Bind
