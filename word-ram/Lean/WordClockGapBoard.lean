import WordClockGapChange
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

def cold (tx:List Nat) (postPtr:Nat→Nat) (lane up:Bool) (j:Nat):Prop:=
  safe j ∧ ∀i∈tx,j≠postPtr i+offset lane up
def head (s:Slots) (k:Nat):=s 8+3*k
def lastAddr (s:Slots) (k:Nat):=s 10-(3*k+1)
def reader (s:Slots) (a:Nat) (lane:Bool):=if lane then s a+1 else s (s a)

structure Board (s:Slots) (x:Sheet F P) (sc:Scalars P) (u:Input F P) (name postPtr:Nat→Nat)
    (lane sideBit up:Bool) (tx rx:List Nat) (line:Nat) (V:Store) (M:Nat→Int)
    (mapping:Coord→Option Nat) (m:Nat):Prop where
  zero:s 2=0
  origin:Bias.Focused sc u x V M mapping m (s 17)
  pos:0<s 17
  flag:s 31=0→first x=none
  key:0<s 31→Cuts.Pivot sc u x true mapping m (s 28) (s 29) V M
  stop:s 9=s 8+3*tx.length
  bottom:s 11=line
  cursor:s 10=loc line rx.length
  send:∀k i,tx[k]?=some i→
    role x i=.plus ∧
    cold tx postPtr lane up (head s k) ∧
    cold tx postPtr lane up (s (head s k)) ∧ 16<s (head s k) ∧
    s (s (head s k))=postPtr i ∧ 31<postPtr i ∧
    cold tx postPtr lane up (reader s (head s k) lane) ∧
    Alarm.Label sc (Ground u) V M mapping m (s (reader s (head s k) lane)) (Cuts.launch sc x i lane)
  recv:∀k j,rx[k]?=some j→ j∈raw x lane sideBit ∧ 16<lastAddr s k ∧
    cold tx postPtr lane up (lastAddr s k) ∧ 16<s (lastAddr s k) ∧
    cold tx postPtr lane up (s (lastAddr s k)+1) ∧ s (s (lastAddr s k)+1)=name j

theorem Board.edge (a:Board s x sc u name postPtr lane sideBit up (i::tx) rx line V M mapping m)
    (yes:∀j,rx.head?=some j→ resultBit=prior x lane up i j)
    (blank:rx=[]→ resultBit=true):
    Edge s x sc u name lane sideBit up i V M mapping m resultBit ∧
    cell s lane up=postPtr i+offset lane up ∧ 31<postPtr i:=by
  obtain ⟨send,_,_,p,slot,high,_,label⟩:=a.send 0 i rfl
  have endAt:=a.stop
  have cur:=a.cursor
  have b:=a.bottom
  rw [List.length_cons] at endAt
  unfold loc at cur
  refine ⟨⟨by omega,p,by change 16<s (s (head s 0)); rw [slot];omega,send,label,
    a.zero,a.origin,a.pos,a.flag,a.key,?_,?_⟩,congrArg (·+offset lane up) slot,high⟩
  · intro h; apply blank;apply List.length_eq_zero_iff.mp;omega
  intro h
  cases rx with
  | nil=>simp at cur;omega
  | cons j tail=>
    obtain ⟨in_,hi,_,gt,_,ptr⟩:=a.recv 0 j rfl
    exact ⟨j,in_,yes j rfl,by unfold lastAddr at hi;omega,gt,ptr⟩

theorem Board.update (a:Board s x sc u name postPtr lane sideBit up (i::tx) rx line V M mapping m)
    (edit:Change s t lane up resultBit) (someRx:resultBit=false→ rx≠[]):
    Board t x sc u name postPtr lane sideBit up (if resultBit then tx else i::tx)
      (if resultBit then rx else rx.tail) line V M mapping m:=by
  obtain ⟨_,_,_,_,entry,high,_,_⟩:=a.send 0 i rfl
  have cellEq:cell s lane up=postPtr i+offset lane up:=congrArg (·+offset lane up) entry
  have keep (k:Nat) (ck:cold (i::tx) postPtr lane up k):t k=s k:=
    edit.preserved k ck.1 (by rw [cellEq];exact fun _=>ck.2 i (by simp))
  have regs (k:Nat) (off:safe k) (lo:k≤31):t k=s k:=
    edit.preserved k off (by rw [cellEq];omega)
  have reduce (k:Nat) (ck:cold (i::tx) postPtr lane up k):
      cold (if resultBit then tx else i::tx) postPtr lane up k:=by
    cases resultBit
    · exact ck
    exact ⟨ck.1,fun j m=>ck.2 _ (List.mem_cons_of_mem _ m)⟩
  have r17:=regs 17 (by unfold safe out;decide) (by decide)
  have r31:=regs 31 (by unfold safe out;decide) (by decide)
  refine ⟨(regs 2 (by unfold safe out;decide) (by decide)).trans a.zero,
    by rw [r17];exact a.origin,by rw [r17];exact a.pos,by rw [r31];exact a.flag,?_,?_,
    (regs 11 (by unfold safe out;decide) (by decide)).trans a.bottom,?_,?_,?_⟩
  · rw [r31,regs 28 (by unfold safe out;decide) (by decide),regs 29 (by unfold safe out;decide) (by decide)]
    exact a.key
  · rw [regs 9 (by unfold safe out;decide) (by decide),a.stop,edit.left]
    cases resultBit <;>simp;omega
  · rw [edit.right,a.cursor]
    unfold loc
    cases resultBit
    · have nz:=someRx rfl
      have:=List.length_pos_of_ne_nil nz
      simp;omega
    rfl
  · intro k v hit
    obtain ⟨l,atOld,step⟩:∃l,(i::tx)[l]?=some v ∧ head t k=head s l:=by
      have h:=edit.left
      cases resultBit
      · exact ⟨k,hit,by unfold head;rw [h];rfl⟩
      exact ⟨k+1,hit,by unfold head;rw [h];simp;omega⟩
    obtain ⟨role',ha,hb,lo,id',gt,hd,lab⟩:=a.send l v atOld
    rw [step,keep _ ha,keep _ hb]
    have readEq:reader t (head s l) lane=reader s (head s l) lane:=by
      unfold reader;rw [keep _ ha,keep _ hb]
    rw [readEq,keep _ hd]
    exact ⟨role',reduce _ ha,reduce _ hb,lo,id',gt,reduce _ hd,lab⟩
  intro k v hit
  obtain ⟨l,atOld,step⟩:∃l,rx[l]?=some v ∧ lastAddr t k=lastAddr s l:=by
    have h:=edit.right
    cases resultBit
    · refine ⟨k+1,?_,by unfold lastAddr;rw [h];simp;omega⟩
      simpa using hit
    exact ⟨k,hit,by unfold lastAddr;rw [h];rfl⟩
  obtain ⟨r,hi,ha,gt,hb,ptr⟩:=a.recv l v atOld
  rw [step,keep _ ha,keep _ hb]
  exact ⟨r,hi,reduce _ ha,gt,reduce _ hb,ptr⟩

#print axioms Board.update
end Gap
end Clock.Agenda
end WordAudit
