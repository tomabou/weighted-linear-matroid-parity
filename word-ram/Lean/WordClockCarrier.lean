import WordClockSplit
import WordClockAtlas
import WordClockSelector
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

def tunedPc (pc:Nat):=exitPc pc+width tune
def settledPc (pc:Nat):=LabelMap.nextPc (tunedPc pc)
def image (pc:Nat):List Code:=laneCode pc ++ (emit tune (exitPc pc) ++ LabelMap.code (tunedPc pc))

theorem sizeLane (pc:Nat) : (laneCode pc).length=
    width Gather.full+1+12+15+width Squeeze.machine:=by
  simp only [laneCode,List.length_append,WordAudit.Foreign.Weave.span]
  rw [show (gate (exitPc pc)).length=1 from rfl,
    show (reader (squeezePc pc) (controlPc pc)).length=12 from rfl,
    show (Merge.code (controlPc pc) (agendaPc pc)).length=15 from rfl]
  omega

theorem splitImage (placement:At pc (image pc) prog) (hi:Small b (settledPc pc)):
    At pc (laneCode pc) prog ∧ Lines b (exitPc pc) (emit tune (exitPc pc)) prog ∧
    Scatter.Layout b (tunedPc pc) (LabelMap.loadPc (tunedPc pc))
      (LabelMap.finishPc (tunedPc pc)) prog ∧ Small b (exitPc pc):=by
  have r:=placement.split (sizeLane pc)
  have eq:pc+(width Gather.full+1+12+15+width Squeeze.machine)=exitPc pc:=by
    unfold exitPc squeezePc controlPc agendaPc gatePc;omega
  rw [eq] at r
  have t:=r.2.split (WordAudit.Foreign.Weave.span tune (exitPc pc))
  have h:=LabelMap.layout t.2 hi
  have s:Small b (tunedPc pc):=hi.down (by
    unfold settledPc LabelMap.nextPc LabelMap.finishPc LabelMap.loadPc;omega)
  exact ⟨r.1,t.1.lines (WordAudit.Foreign.Weave.span ..) s,
    ⟨h.src,h.first,h.loop,h.endAt⟩,s.down (Nat.le_add_right _ _)⟩

open Shelf (height span cells lbuf rbuf)
theorem split (g:Nat) (pos:0<g) (small:32*g≤N) (low:3*N≤D₀)
    (start:D₀+53*N≤line) (stop:line+N≤D₀+56*N):
    Split D₀ N (Agenda.shift D₀ N) (lbuf D₀ N g) (rbuf D₀ N g) (height g) line (D₀+56*N):=by
  obtain ⟨_,_,lim,head,shadow⟩:=separate D₀ N low
  have k:=Shelf.layout (D₀:=D₀) pos small
  have l:D₀+42*N≤lbuf D₀ N g:=by unfold lbuf Shelf.mark Shelf.links Shelf.cells;omega
  have e:lbuf D₀ N g+Shelf.span g=rbuf D₀ N g:=rfl
  exact ⟨lim,head,shadow,l,by omega,by change lbuf D₀ N g+Shelf.span g≤_;omega,k,start,stop,rfl⟩

def hush (i:Nat):=i<6 ∨ 26<i
def far (D N p line len i:Nat):=(i<p∨D+48*N≤i) ∧
  (i<line∨loc line len≤i) ∧ (i<D+56*N∨D+57*N≤i)
structure Kept (σ τ:State b f) (D N p line len:Nat) :Prop where
  ix:∀i,Small b i→hush i→far D N p line len i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem hold {z:WordAudit.Foreign.Weave.Slots} (e:Split D₀ N shift p q d line backup) (left:p≤q) (s:LaneFrame σ τ d p q)
    (pr:Prepared (index τ) k z) (same:∀i,Small b i→index υ i=z i)
    (data:υ.data=τ.data) (out:υ.out=τ.out)
    {γ:State b f} (v:Scatter.Preserved υ γ backup N line k):
    Kept σ γ D₀ N p line k:=by
  obtain ⟨_,_,_,lp,lq,rp,rq,_,_,cut⟩:=e
  refine ⟨?_,v.data.trans (data.trans s.data),v.out.trans (out.trans s.out)⟩
  intro i hi ok seen
  unfold hush at ok
  rcases seen with ⟨off,before,after⟩
  rw [v.regs _ hi (by unfold Scatter.keep;omega) before (by omega),same _ hi,
    pr.keep _ (by unfold tuning;omega)]
  exact s.same _ hi (by unfold quiet;omega) (by unfold clearBand;omega)

#print axioms hold
#print axioms split
end Clock.Agenda
end WordAudit
