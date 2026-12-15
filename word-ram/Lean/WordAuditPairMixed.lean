import WordAuditPairChild
import WordAuditPairMate
import WordGaugeAwake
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

open WordRAM.Native.Low32.Chrono (tracks Seen)
open WordRAM.Native.Low32.Chrono.Tint (number)
open WordAudit.Pairs.Build (physical)
def mixed (q:Tiles) (g:Nat) (s:Frontline F P) (i:Nat):Nat:=
  if i∈q.ports ∧ i≠q.t then g+q.key i+1 else number s.desk i

theorem mixed_read (c:Small b 66)
    (orig:tracks M 0 N (number s.desk))
    (half:Half M h N s name q₀ g) (fr:Residue h a' s q₀):
    tracks a' 0 N (mixed q₀ g s):=by
  intro i hi
  rw [fr.cells 8 (c.down (by decide)) 0 small_zero (by decide),mixed]
  split
  next hit=>exact half.key i hit.1 hit.2
  next no=>
    have off:i∉q₀.ports ∨ i=q₀.t:=by
      by_cases e:i∈q₀.ports
      · exact .inr (Classical.byContradiction fun ne=>no ⟨e,ne⟩)
      exact .inl e
    exact (half.other i hi off).trans (orig i hi)

local notation "D₀" => x.book.stalk k
local notation "s₀" => x.pre.line
theorem on_port (r:Realized sc u x k t) (m:i∈(Q).ports):
    (s₀).desk.s.g.block i=(s₀).desk.s.g.block D₀ ∧ i≠D₀:=by
  have a:=r.pre.state.mounted.st
  have on: x.book.sets k i=true:=(r.sites.door.reach _ (Tiles.listed.mp m).1).2
  exact (a.tagAll r.sites.mem r.sites.pay (physical r m)).mp on

theorem covered (r:Realized sc u x k t)
    (sz:∀i∈(s₀).desk.shelf.axes,i<N) (g:Nat):
    ∀i,(s₀).desk.s.g.role i=.plus→Seen (mixed Q g s₀) N ((s₀).desk.s.g.block i+1):=by
  intro i plus
  have a:=r.pre.state.mounted.st
  have dl:D₀∈(s₀).desk.shelf.axes:=a.armed.ready.live.live (a.flag r.sites.mem r.sites.pay).2
  by_cases eq:(s₀).desk.s.g.block i=(s₀).desk.s.g.block D₀
  · have nd:D₀∉(Q).ports:=fun m=>(on_port r m).2 rfl
    exact ⟨D₀,sz _ dl,by simp [mixed,nd,number,dl,eq]⟩
  have mi:=a.armed.ready.live.live plus
  have ni:i∉(Q).ports:=fun m=>eq (on_port r m).1
  exact ⟨i,sz _ mi,by simp [mixed,ni,number,mi]⟩

#print axioms covered
end WordAudit.Pairs.Reply
