import WordClockGapDraw
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}


namespace Gap
open Cuts (bank gap mask dir)
variable {up:Bool} {rx tx:List Nat}

open WordClockMin (role first pair cutoff bid)
variable {r₂ r₃:Nat}

open WordAudit.Foreign.Weave
variable {s t:Slots}

theorem signed
    (L:Layout b pc lane up prog) (bids:ReadyClock sc u x)
    (send:role x i=.plus) (hit:j∈raw x lane sideBit)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (sender:Alarm.Label sc (Ground u) V M mapping m (s (s 16)) (Cuts.launch sc x i lane))
    (receiver:s (s 15)=name j)
    (origin:Bias.Focused sc u x V M mapping m (s 17)) (originPos:0<s 17)
    (key:up=true→Cuts.Pivot sc u x true mapping m (s 28) (s 29) V M)
    (low:Capped s n) (sm:Small b n) (room:Small b 31):
    ∃Y t,Run C I prog ⟨view σ s (pc+11),H⟩
      (.step ⟨view σ s (chosen pc (prior x lane up i j)),Y⟩) t ∧
      t≤269+2427*r+209*w ∧ Virtual.Table Y V M m r w K:=by
  let z:=view σ s (pc+11)
  have cap:=L.cap
  have l₁:WordRAM.Native.fetch prog z=.prepare (plan up):=by
    unfold WordRAM.Native.fetch z
    rw [pc_val (cap.down (by omega)),L.sign.line _ (show 0<2 by decide)];rfl
  have l₂:WordRAM.Native.fetch prog (next z)=.branch Alias.digitRow Alias.compareGram (chosen pc (!up)):=by
    unfold WordRAM.Native.fetch z
    rw [stepped (cap.down (by omega)),pc_val (cap.down (by omega)),L.sign.line _ (show 1<2 by decide)];rfl
  have f:(labelAt z (.ptr 16))=s (s 16):=fetch_at (room.down (by decide)) low sm
  have g:(labelAt z (.ptr 15))=s (s 15):=fetch_at (room.down (by decide)) low sm
  have e (a:Nat) (h:a≤31):index z a=s a:=index_at (room.down h) (sm.down (low _))
  obtain ⟨t,run,bill,table⟩:=probe (C:=C) (I:=I) bids send hit eq (by rw [f];exact sender)
    (g.trans receiver) (by rw [e _ (by decide)];exact origin) (by rw [e _ (by decide)];exact originPos)
    (by rw [e 28 (by decide),e 29 (by decide)];exact key) l₁ l₂
  let Y:=setup z H (plan up)
  have jmp:=move (C:=C) (I:=I) (σ:=σ) (s:=s) (H:=Y) L.jump
  unfold z at run
  rw [stepped (cap.down (by omega)),stepped (cap.down (by omega))] at run
  unfold jumpWhen at run
  generalize prior x lane up i j=flag at run ⊢
  cases up <;>cases flag <;>simp at run
  · exact ⟨Y,_,run.append jmp,by omega,table⟩
  · exact ⟨Y,_,run,by omega,table⟩
  · exact ⟨Y,_,run,by omega,table⟩
  · exact ⟨Y,_,run.append jmp,by omega,table⟩
#print axioms signed
end Gap
end Clock.Agenda
end WordAudit
