import WordClockSortRun
import WordClockTies
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)
theorem orderedAxis (L:Program b start stop pc prog) (bids:ReadyClock sc u x)
    (d:Nat) (hxs:xs=raw x lane sideBit)
    (ready:Tape σ start base (agenda d p q xs.length))
    (region:Area b (base+(agenda d p q xs.length).length) p q xs.length)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (source:Loaded σ (seed d p q) name xs)
    (limit:xs.length≤2^d) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      Loaded τ q name (FiveScanFast.axis (task x) lane sideBit) ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q xs.length ∧ cost≤sortCharge r w d xs.length := by
  have nd:xs.Nodup:=by
    rw [hxs];exact bids.1.state.mounted.st.armed.ready.live.sparse.1.filter _
  have h: FiveScan.heightLe (task x)=compareBy (bankKey x lane) := by
    funext i j;exact bankOrder _ _ _ _
  rw [stableAxis bids,←hxs,h,←equality _ _ _ d xs limit nd]
  · exact ordered L bids d ready region eq source limit (by rw [hxs];exact fun _ h=>h)
  · intro i j k p q;exact decide_eq_true (Std.le_trans (of_decide_eq_true p) (of_decide_eq_true q))
  · intro i j;simp [compareBy];exact Std.le_total

#print axioms orderedAxis
end Clock.Agenda
end WordAudit

