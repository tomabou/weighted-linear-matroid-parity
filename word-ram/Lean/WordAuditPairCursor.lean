import WordAuditPairMate
namespace WordAudit.Pairs.Reply
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

def stream (σ:State b f) (p:Nat):StencilPivotQueue.Pairs→Prop
  | []=>True
  | (x,y)::ps=>index σ p=x ∧ index σ (p+1)=y ∧ stream σ (p+2) ps

structure Queue (σ:State b f) (ps:StencilPivotQueue.Pairs):Prop where
  high:28<index σ 28
  stop:index σ 29=index σ 28+2*ps.length
  data:stream σ (index σ 28) ps

def Safe (σ τ:State b f):Prop:=
  (∀i,Small b i→i≠28→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out

def turn (σ:State b f):=bump (bump σ 28) 28

theorem Safe.trans (a:Safe σ τ) (f:Safe τ υ):Safe σ υ:=
  ⟨fun i si ne=>(f.1 i si ne).trans (a.1 i si ne),f.2.1.trans a.2.1,f.2.2.trans a.2.2⟩

theorem Safe.transport (a:Safe σ τ) (read:stream σ p ps) (lo:28<p) (hi:Small b (p+2*ps.length)):
    stream τ p ps:=by
  induction ps generalizing p with
  | nil=>trivial
  | cons e tail ih=>
    obtain ⟨d,r⟩:=e
    rw [stream] at read ⊢
    rw [List.length_cons] at hi
    exact ⟨(a.1 _ (hi.down (by omega)) (by omega)).trans read.1,
      (a.1 _ (hi.down (by omega)) (by omega)).trans read.2.1,ih read.2.2 (by omega) (hi.down (by omega))⟩

theorem ptr (σ:State b f) : labelAt σ (.ptr 28) = index σ (index σ 28) := by
  have e : socket σ (.ptr 28) = idx b (index σ 28) := by
    apply Fin.ext
    exact (idx_eq (σ.ix (idx b 28)).isLt).symm
  rw [labelAt,e];rfl

theorem advance (c:Small b 66) (w:Queue σ ((i,j)::ps)):
    Queue (turn σ) ps ∧ Safe σ (turn σ) ∧
      labelAt σ (.ptr 28)=i ∧ labelAt (bump σ 28) (.ptr 28)=j ∧ index σ 28<index σ 29:=by
  have lo:=w.high
  have stop:=w.stop
  rw [List.length_cons] at stop
  have cap:Small b (index σ 29):=(σ.ix (idx b 29)).isLt
  have sm:Small b 28:=c.down (by decide)
  have st:Small b 29:=c.down (by decide)
  have jumped:Safe σ (bump σ 28):=⟨fun _ si ne=>bump_other _ sm si ne,rfl,rfl⟩
  have fixed:Safe σ (turn σ):=jumped.trans ⟨fun _ si ne=>bump_other _ sm si ne,rfl,rfl⟩
  have step:index (bump σ 28) 28=index σ 28+1:=
    bump_read σ 28 (cap.down (show index σ 28+1≤index σ 29 by omega))
  have two:index (turn σ) 28=index σ 28+2:=by
    have plus:index (turn σ) 28=index (bump σ 28) 28+1:=
      bump_read _ 28 (cap.down (show index (bump σ 28) 28+1≤index σ 29 by omega))
    omega
  have data:=w.data
  rw [stream] at data
  refine ⟨⟨by omega,?_,?_⟩,fixed,?_,?_,by omega⟩
  · rw [fixed.1 _ st (by decide)];omega
  · rw [two]
    exact fixed.transport data.2.2 (by omega) (cap.down (by omega))
  · exact (ptr _).trans data.1
  rw [ptr]
  rw [step,jumped.1 _ (cap.down (by omega)) (by omega)]
  exact data.2.1

#print axioms advance
end WordAudit.Pairs.Reply
