import WordFieldDirectCPU
import WordFieldCapCarry
import WordGiftPads
import WordGaugeStamp
import WordFieldCapKeep
import WordFieldRange
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




open FieldCPU.Gift.Restore (Pads Entry)
open Consult.Roster (Slots)
open Gather (desc)
variable {Q:Slots} {lhs rhs:Nat→Nat} {rows:Nat}

structure Warm (h:Mem b) (u:Input F P) (x:Sheet F P) (Q:Slots) (D₀:Nat→Nat) : Prop where
  view:Model h (physical u.n) x.line.desk
  blocks:tracks h 0 (physical u.n) (number x.line.desk)
  send:∀i∈axes x,WordClockMin.role x i=.plus→
    0<Q.sender i ∧ get h .gram 13 (i+1) 1=Q.sender i
  pos:∀i∈axes x,0<D₀ i

structure Direct (V:Store) (M:Nat→Int) (lhs rhs:Nat→Nat) (rows m:Nat) : Prop where
  zero:V 0=(fun _=>0)
  main:M 0=0
  size:rows≤m
  first:∀i,0<i→i<rows→ lhs i=i
  second:∀i,0<i→i<rows→ rhs i=0

theorem Direct.read {X:ParityPrice.Lex P} (e:Direct V M lhs rhs rows m)
    (r:Stitch.Resident sc (Ground u) V M dec rows i X) (pos:0<i) :
    Label sc (Ground u) (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs) dec m i X:=by
  have l:=e.first i pos r.live
  have t:=e.second i pos r.live
  refine ⟨⟨Nat.lt_of_lt_of_le r.live e.size,?_,?_⟩,pos⟩
  · unfold Virtual.prices;rw [l,t,e.main,Int.add_zero];exact r.main
  have same:Virtual.vector V lhs rhs i=V i:=by
    funext c;unfold Virtual.vector;rw [l,t,e.zero];simp
  rw [same];exact r.aux

theorem source (en:Enabled T sc u x) (a:Ready sc u x) (tr:Tracked u x D)
    (pads:Pads file sc u x V M rows r w₀ K Q D₀)
    (live:Warm file.main u x Q D₀) (e:Direct V M lhs rhs rows m) :
    Supply file.main (physical u.n) x Q.sender D₀ ∧
    Accounts sc u x (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
      (desc w₀ (grand u)) m Q.sender D₀ := by
  have lim:=WordSize.tickets a tr
  have size:2*grand u≤physical u.n:=by have:=(WordAudit.sizes en.legal).2.1;omega
  refine ⟨⟨pads.ordered,live.view,live.blocks,pads.mask,(Packed.high en.legal en.reached).2,
    fun k mk=>((Stamp.capacity en.legal en.reached).2 k mk).1,lim.trans size,
    fun i m p=>(live.send i m p).2,fun _ m=>pads.ptr _ (tipLive a m)⟩,⟨?_,?_⟩⟩
  · intro i mi p
    exact e.read (pads.keys.sender ⟨i,p⟩) (live.send i mi p).1
  intro k mk;exact e.read (pads.prices _ (tipLive a mk)) (live.pos _ (tipLive a mk))
#print axioms source
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
