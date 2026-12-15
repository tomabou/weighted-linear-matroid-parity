import WordClockGapEdge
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

variable {resultBit:Bool}

def safe (j:Nat):Prop:=out j ∧ j≠8 ∧ j≠10
def cell (s:Slots) (lane up:Bool):=s (s (s 8))+offset lane up
structure Change (s t:Slots) (lane up yes:Bool):Prop where
  left:t 8=if yes then s 8+3 else s 8
  right:t 10=if yes then s 10 else s 10-3
  preserved:∀j,safe j→(yes=true→j≠cell s lane up)→t j=s j
  wrote:yes=true→t (cell s lane up)=s 10

theorem changeStep
    (L:Layout b pc lane up prog) (bids:ReadyClock sc u x)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (e:Edge s x sc u name lane sideBit up i V M mapping m resultBit)
    (low:Capped s n) (sm:Small b (n+16)) (room:Small b 31):
    ∃Y t q,Run C I prog ⟨view σ s pc,H⟩
      (.step ⟨view σ t pc,Y⟩) q ∧
      q≤292+2427*r+209*w ∧ Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      Capped t (n+16) ∧ Change s t lane up resultBit:=by
  obtain ⟨Y,v,q,run,bill,tbl,size,place,same⟩:=
    route (C:=C) (I:=I) (σ:=σ) L bids eq e low (sm.down (by omega)) room
  have active:Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc:=
    ⟨tbl,eq.stored,eq.order,eq.covers,eq.size,eq.room⟩
  cases resultBit
  · obtain ⟨t,d,cursor,frame⟩:=roll v
    have issue:=(run.append (d.compile L.back (room.down (by decide)) size (sm.down (by omega)))).append (move L.j₀)
    refine ⟨Y,t,_,issue,by omega,active,fun j=>Nat.le_trans (d.boundary size j) (by omega),?_,?_,?_,?_⟩
    · exact (frame 8 (by decide)).trans (same 8 (by decide))
    · rw [cursor,same 10 (by decide)];rfl
    · intro j h _
      exact (frame j h.2.2).trans (same j h.1)
    · simp
  obtain ⟨t,d,cursor,saved,frame⟩:=stamp v lane up (by rw [place];exact e.row)
  have middle:=run.append (d.compile L.save (room.down (by cases lane<;>cases up<;>decide)) size sm)
  rw [show width (retire lane up)=8 by cases lane<;>cases up<;>decide] at middle
  have issue:=middle.append (move L.j₁)
  have eqslot:slot v lane up=cell s lane up:=by rw [slot,cell,place]
  have hit:16<cell s lane up:=by have:=e.row; unfold cell;omega
  rw [eqslot] at saved frame
  refine ⟨Y,t,_,issue,by omega,active,d.boundary size,?_,?_,?_,?_⟩
  · rw [cursor,same 8 (by decide)];rfl
  · exact (frame 10 (by decide) (by decide) (by omega)).trans (same 10 (by decide))
  · intro j h a
    have:=h.1
    exact (frame j h.2.1 (by unfold out at this;omega) (a rfl)).trans (same j h.1)
  · exact fun _=>saved.trans (same 10 (by decide))

#print axioms changeStep
end Gap
end Clock.Agenda
end WordAudit
