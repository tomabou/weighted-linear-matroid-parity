import WordClockGap
import WordClockPositive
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

def plan (up:Bool):Args:=
  if up then Virtual.args (.reg 28) (.reg 29) (.ptr 16) (.ptr 15)
  else Virtual.triple (.ptr 16) (.ptr 15) (.reg 17) (.reg 17)
def jumpWhen (x:Sheet F P) (lane up:Bool) (i j:Nat) := prior x lane up i j != up

theorem probe
    (bids:ReadyClock sc u x) (send:role x i=.plus) (hit:j∈raw x lane sideBit)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (sender:Alarm.Label sc (Ground u) V M mapping m (labelAt σ (.ptr 16)) (Cuts.launch sc x i lane))
    (receiver:labelAt σ (.ptr 15)=name j)
    (origin:Bias.Focused sc u x V M mapping m (index σ 17))
    (originPos:0<index σ 17)
    (key:up=true→Cuts.Pivot sc u x true mapping m (index σ 28) (index σ 29) V M)
    (l₁:WordRAM.Native.fetch prog σ=.prepare (plan up))
    (l₂:WordRAM.Native.fetch prog (next σ)=.branch Alias.digitRow Alias.compareGram dst):
    ∃t,Run C I prog ⟨σ,H⟩
      (.step ⟨if jumpWhen x lane up i j then go (next σ) dst else next (next σ),
        setup σ H (plan up)⟩) t ∧
      t≤268+2427*r+209*w ∧ Virtual.Table (setup σ H (plan up)) V M m r w K:=by
  obtain ⟨h,lo,hi⟩:=quoteCut bids send hit
  rw [Cuts.keys send hit] at h
  have r₀:=eq.stored j hit
  rw [←receiver] at r₀
  cases up
  · have z:jumpWhen x lane false i j=true ↔ WordClockMin.pair sc x (i,j) ≤ -WordClockMin.o x:=by
      simp [jumpWhen,prior,dir,Cuts.mask,lo]
    simp only [z]
    exact h.withOrigin eq.table (.ptr 16) (.ptr 15) (.reg 17) _ l₁ l₂ eq.order eq.covers sender r₀ origin originPos eq.size eq.room
  obtain ⟨Y,S,T,q,l,r,k⟩:=(key rfl).token
  obtain ⟨z,kz,yy⟩:=(show ∃k,first x=some k ∧ Y=bid x k by simpa using k)
  have z:jumpWhen x lane true i j=true ↔ Y≤WordClockMin.pair sc x (i,j):=by
    simp [jumpWhen,prior,dir,Cuts.mask,hi,cutoff,kz,yy]
  simp only [z]
  exact q.aliased h eq.table (.reg 28) (.reg 29) (.ptr 16) (.ptr 15) _ l₁ l₂ eq.order eq.covers
    l r sender r₀ eq.size eq.room

theorem allPrior (bids:ReadyClock sc u x) (send:role x i=.plus)
    (hit:j∈raw x lane sideBit) (none:first x=Option.none):
    prior x lane true i j=true:=by
  simp [prior,dir,Cuts.mask,(quoteCut bids send hit).2.2,cutoff,none]
#print axioms probe
end Gap
end Clock.Agenda
end WordAudit
