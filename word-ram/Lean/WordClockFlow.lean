import WordClockBlock
import WordClockGatherPad
import WordFieldRange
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
def gatePc (pc:Nat):=pc+width Gather.full
def agendaPc (pc:Nat):=gatePc pc+1
def controlPc (pc:Nat):=agendaPc pc+12
def squeezePc (pc:Nat):=controlPc pc+15
def exitPc (pc:Nat):=squeezePc pc+width Squeeze.machine
def gate (done:Nat):List Code:=[.ordinary (.le (.reg 10) (.reg 2) done)]
def laneCode (pc:Nat):List Code:=emit Gather.full pc ++
  (gate (exitPc pc) ++ (reader (squeezePc pc) (controlPc pc) ++
    (Merge.code (controlPc pc) (agendaPc pc) ++ emit Squeeze.machine (squeezePc pc))))

structure Flow (b pc:Nat) (prog:List Code):Prop where
  gather:Lines b pc (emit Gather.full pc) prog
  test:Lines b (gatePc pc) (gate (exitPc pc)) prog
  sort:Program b (agendaPc pc) (squeezePc pc) (controlPc pc) prog
  squash:Lines b (squeezePc pc) (emit Squeeze.machine (squeezePc pc)) prog

open WordRAM.FieldCPU.Repair.Reseat (At)
theorem place (location:At pc (laneCode pc) prog) (room:Small b (exitPc pc)):
    Flow b pc prog:=by
  have h:=location.split (WordAudit.Foreign.Weave.span Gather.full pc)
  have g:=h.2.split (n:=1) rfl
  have l:=g.2.split (n:=12) rfl
  have t:=l.2.split (n:=15) rfl
  have k:Small b (squeezePc pc):=room.down (Nat.le_add_right _ _)
  have v:Small b (controlPc pc):=k.down (Nat.le_add_right _ _)
  have z:Small b (agendaPc pc):=v.down (Nat.le_add_right _ _)
  have y:Small b (gatePc pc):=z.down (Nat.le_add_right _ _)
  exact ⟨h.1.lines (WordAudit.Foreign.Weave.span ..) y,g.1.lines rfl z,
    ⟨l.1.lines rfl v,t.1.lines rfl k,k⟩,t.2.lines (WordAudit.Foreign.Weave.span ..) room⟩

structure Pattern (σ:State b f) (base d p q:Nat):Prop extends
    Raw σ base (agenda d p q (2^d)) where
  cap:index σ 12=base+(agenda d p q (2^d)).length
  region:Area b (base+(agenda d p q (2^d)).length) p q (2^d)
  baseHigh:22<base
  r2:index σ 2=0
  r8:index σ 8=seed d p q
  r13:index σ 13=q
  r14:index σ 14=q+2^d
  r21:index σ 21=index σ 8
  r22:index σ 22=index σ 8+2^d

theorem either (d p q:Nat):seed d p q=p ∨ seed d p q=q:=by
  induction d generalizing p q with
  | zero=>exact .inr rfl
  | succ d ih=>exact (ih q p).symm

def clearBand (p q d i:Nat):=(i<p ∨ p+2^d≤i) ∧ (i<q ∨ q+2^d≤i)

structure Cleared (σ τ:State b f) (d p q:Nat):Prop where
  same:∀i,Small b i→(i<6∨11≤i ∧ i≠16)→clearBand p q d i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Pattern.forward (h:Pattern σ base d p q) (a:Cleared σ τ d p q)
    (go:τ.pc.val=start):Tape τ start base (agenda d p q (2^d)) ∧
    index τ 13=q ∧ index τ 14=q+2^d:=by
  have left:=h.region.left; have right:=h.region.right;have lo:=h.baseHigh
  have same (i:Nat) (ok:i<6 ∨ 11≤i∧i≠16) (small:i<base+(agenda d p q (2^d)).length):
      index τ i=index σ i:=a.same _ (h.hi.down (by omega)) ok (by unfold clearBand;omega)
  refine ⟨⟨⟨h.lo,h.hi,?_,?_⟩,go,?_⟩,?_,?_⟩
  · exact (same _ (by decide) (by omega)).trans h.head
  · intro j i hit
    have lt:j<(agenda d p q (2^d)).length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact (same _ (by omega) (by omega)).trans (h.cells _ _ hit)
  · exact (same _ (by decide) (by omega)).trans h.cap
  · exact (same _ (by decide) (by omega)).trans h.r13
  · exact (same _ (by decide) (by omega)).trans h.r14

end Clock.Agenda
end WordAudit
