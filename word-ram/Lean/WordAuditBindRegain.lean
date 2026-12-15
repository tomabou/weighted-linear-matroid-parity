import WordAuditBindSettle
import WordAuditLive
import WordFieldRange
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

def protectedAt (h D N i:Nat) :=
  i<2 ∨ (h≤i ∧ i<D+11*N) ∨ (D+14*N≤i ∧ i<D+16*N) ∨ (D+103*N≤i) ∨
    (41≤i ∧ i<h ∧ i<D) ∨ (D+63*N≤i ∧ i<D+65*N)

structure Pre (h D N:Nat) (α β δ σ:State b f):Prop where
  last:Mirror β σ D N
  held:Saved (index δ) (index σ)
  frame:∀i,Small b i→protectedAt h D N i→index σ i=index δ i
  data:σ.data=δ.data
  out:σ.out=δ.out

theorem regain (p:Pre (header tab) D N α β δ σ)
    (done:Closed σ τ δ α D N) (large:40<header tab) (lo:header tab≤D)
    (high:D+103*N≤X.ix (header tab+1)) (_num:0<N)
    (started:Shown C ctrl tab N D X δ n) (hdr:OnHeader α X D N)
    (tail:OnHeader δ X D N) (fit:Small b (D+16*N))
    (small:FieldCPU.Arena.Low τ m):
    Shown C ctrl tab N D X τ m ∧ OnHeader τ X D N:=by
  have eq (i:Nat) (l:Small b i) (e:protectedAt (header tab) D N i):index τ i=index δ i:=by
    refine (done.keep i l ?_ ?_ ?_).trans (p.frame i l e)
    all_goals unfold protectedAt at e
    · unfold Deck.away;omega
    · unfold low;omega
    omega
  refine ⟨⟨?_,done.data.trans (p.data.trans started.data),done.out.trans (p.out.trans started.out),
    fun _ _=>small _⟩,?_⟩
  · intro i si pin
    by_cases h:low i
    · exact (done.lowOK _ h).trans (started.keep i si pin)
    exact (eq i si (by unfold protectedAt;unfold FieldCPU.Arena.pinned at pin;unfold low at h; omega)).trans
      (started.keep i si pin)
  intro i low₀ hi₀
  by_cases h:i<D+14*N
  · exact (done.row i low₀ h).trans (hdr i low₀ hi₀)
  exact (eq i (fit.down (by omega)) (by unfold protectedAt;omega)).trans (tail i low₀ hi₀)

#print axioms regain
end WordAudit.Clock.Bind
