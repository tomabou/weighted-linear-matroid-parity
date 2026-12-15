import WordClockGapBoard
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

variable {postPtr:Nat→Nat}

variable {J₁ J₂:Nat→Nat}

def cache (D N:Nat) (name:Nat→Nat) (i:Nat):=D+96*N+5*name i
def label (p N:Nat) (name:Nat→Nat) (i:Nat) (lane:Bool):=
  if lane then p+name i else p+N+name i

structure Loaded (σ:State b f) (D N p:Nat):Prop where
  low:31<D+57*N
  pair:∀j<N,index σ (D+57*N+2*j)=D+96*N+5*j
  tags:∀j<N,index σ (D+57*N+2*j+1)=p+j
  mix:∀j<N,index σ (D+96*N+5*j)=p+N+j

structure Position (σ:State b f) (x:Sheet F P) (sc:Scalars P) (u:Input F P)
    (name:Nat→Nat) (D N p base line:Nat) (lane sideBit:Bool) (V:Store) (M:Nat→Int)
    (mapping:Coord→Option Nat) (m:Nat) (J₁ J₂:Nat→Nat):Prop where
  mem:Loaded σ D N p
  ids:∀i∈(task x).xs,name i<N
  zero:index σ 2=0
  origin:Bias.Focused sc u x V M mapping m (index σ 17)
  pos:0<index σ 17
  flag:index σ 31=0→first x=none
  key:0<index σ 31→Cuts.Pivot sc u x true mapping m (index σ 28) (index σ 29) V M
  labels:∀i,role x i=.plus→
    Alarm.Label sc (Ground u) V M mapping m (label p N name i lane) (Cuts.launch sc x i lane)
  start:index σ 8=base+2
  stop:index σ 9=loc base (current x true sideBit).length+2
  bottom:index σ 11=line
  cursor:index σ 10=loc line (current x lane (!sideBit)).length
  sMin:16<base
  rMin:16<line
  sMax:loc base (current x true sideBit).length≤D+57*N
  rMax:loc line (current x lane (!sideBit)).length≤D+57*N
  send:Cycle.Array σ base (current x true sideBit) x.line.desk.s.g.block J₁ (pointer D N name)
  recv:Cycle.Array σ line (current x lane (!sideBit)) x.line.desk.s.g.block J₂ (pointer D N name)

theorem Position.board
    (a:Position σ x sc u name D₀ N p base line lane sideBit V M mapping m J₁ J₂)
    (bids:ReadyClock sc u x) (up:Bool):
    Board (index σ) x sc u (aliasOf p name) (cache D₀ N name) lane (!sideBit) up
      (current x true sideBit) (current x lane (!sideBit)).reverse line V M mapping m:=by
  have free (j:Nat) (lo:16<j) (hi:j<D₀+96*N):
      cold (current x true sideBit) (cache D₀ N name) lane up j:=by
    exact ⟨by unfold safe out;omega,fun i _=>by unfold cache;omega⟩
  refine ⟨a.zero,a.origin,a.pos,a.flag,a.key,?_,a.bottom,by rw [List.length_reverse,a.cursor],?_,?_⟩
  · rw [a.stop,a.start,loc];omega
  ·
    intro k i hit
    have mem:=List.mem_of_getElem? hit
    have valid:=a.ids i ((members bids _ _).1 mem)
    have l:=a.mem.low
    have sk:k<(current x true sideBit).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have g:=a.sMax;have e:=a.sMin
    have raw₀:i∈raw x true sideBit:=by
      unfold current at mem
      rw [stableAxis bids] at mem
      exact List.mem_mergeSort.mp mem
    have send:=_root_.of_decide_eq_true (laneInfo raw₀).2.2
    have look:head (index σ) k=loc base k+2:=by rw [head,a.start,loc];omega
    rw [look]
    have entry: index σ (loc base k+2)=D₀+57*N+2*name i:=(a.send.cells k i hit).2.2
    rw [entry,a.mem.pair _ valid]
    refine ⟨send,free _ (by unfold loc;omega) (by unfold loc at *;omega),
      free _ (by omega) (by omega),by omega,rfl,by unfold cache;omega,?_,?_⟩
    · unfold reader
      rw [entry,a.mem.pair _ valid]
      cases lane
      · refine ⟨by unfold safe out;simp;omega,?_⟩
        intro j _
        have high:1≤offset false up ∧ offset false up≤4:=by cases up<;>decide
        unfold cache
        simp
        omega
      exact free _ (by simp;omega) (by simp;omega)
    · have z:=a.labels i send
      unfold reader
      rw [entry,a.mem.pair _ valid]
      cases lane
      · rw [ite_eq_right (by decide),a.mem.mix _ valid];exact z
      rw [ite_eq_left rfl,a.mem.tags _ valid];exact z
  ·
    intro k j hit
    have len: k<(current x lane (!sideBit)).length:=by
      simpa using (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.getElem?_reverse len] at hit
    have mem:=List.mem_of_getElem? hit
    have valid:=a.ids j ((members bids _ _).1 mem)
    have l:=a.mem.low;have h:=a.rMax;have e:=a.rMin
    have raw₀:j∈raw x lane (!sideBit):=by
      unfold current at mem
      rw [stableAxis bids] at mem
      exact List.mem_mergeSort.mp mem
    have value:index σ (lastAddr (index σ) k)=D₀+57*N+2*name j:=by
      rw [lastAddr,a.cursor]
      convert (a.recv.cells _ _ hit).2.2 using 2
      · unfold loc;omega
      · rfl
    rw [value,a.mem.tags _ valid]
    have lt:16<lastAddr (index σ) k:=by rw [lastAddr,a.cursor,loc];omega
    exact ⟨raw₀,lt,free _ lt (by rw [lastAddr,a.cursor];omega),
      by omega,free _ (by omega) (by omega),rfl⟩

#print axioms Position.board
end Gap
end Clock.Agenda
end WordAudit
