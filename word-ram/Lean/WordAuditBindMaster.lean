import WordAuditBindOverlay
import WordAuditBindPrimer
import WordGaugeChildResident
import WordSalarySupply
namespace WordAudit.Anchor.Primer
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
  {b k d i j l N:Nat} {name:Nat→Nat} {h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}


structure Master (sc:Scalars P) (u:Input F P) (z x:Sheet F P) (buf:Nat→Nat→Int)
    (k:Nat) (t:WordAudit.Tick F P) (H:File b) (name:Nat→Nat)
    (top r w N base m:Nat) (V:Store):Prop where
  real:Realized sc u x k t
  same:axes x.pre=axes x
  auth:Ready sc u x
  age:WordOrbit.Address.Fits x name top
  range:top≤N
  cap:Small b (2*N)
  size:2*grand u≤N
  cut:∀i∈x.book.cs,i<N
  aim:Build.Aim H.main x.pre.line name N
  tabs:Nest.Tabs H.main N x.book
  routes:Chrono.Record.Data H.main N x
  tracks:Chrono.tracks H.main 0 N (Chrono.Tint.number x.pre.line.desk)
  gates:Chrono.Tint.Entry.Wired H.main x.pre.line.desk.s
  input:Spray.InputAt H.main (axes x) name N base
  orig:Ready sc u z
  low:LowBank sc (grand u) z.book buf
  stable:Stable z.book x
  valid:¬Sealed x.line x.book k
  rev:(WordRAM.order r w).filterMap (desc w (grand u))=(List.range (grand u)).reverse
  cover:WordRoll.Covers (desc w (grand u)) (grand u)
  center:∃M:Nat→Int,Centers.Bank sc u z V M (desc w (grand u)) m base
  sr:WordRAM.get H.main .gram 29 0 0=r
  sw:WordRAM.get H.main .gram 29 0 1=w
  capacity:Small b m
  table:WordRAM.Table H.aux V m r w
  pos:0<w
  fit:grand u≤r*w
  norm:∀i d,(V i d).natAbs≤16
  safe:Room b 2 1 16 w
end WordAudit.Anchor.Primer
