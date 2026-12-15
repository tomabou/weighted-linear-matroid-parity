import WordFieldCapFused
import WordClockTax
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 320000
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

theorem log (pos:0<grand u) (bound:N≤128*grand u) :
    5≤depth (6*grand u) ∧ (2*(64*N)).log2 ≤ depth (6*grand u)+14 := by
  have h:=FiveIndexCost.monotone (show 8≤2*(6*grand u) by omega)
  have p : 2*(6*grand u)<2^((2*(6*grand u)).log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  change 3≤_ at h
  unfold depth
  constructor
  · omega
  by_cases z:N=0
  · simp [z]
  have q:2*(64*N)<2^(((2*(6*grand u)).log2+1)+14):=by
    rw [Nat.pow_add,show 2^14=16384 by decide];omega
  have g:=(Nat.log2_lt (n:=2*(64*N)) (by omega)).mpr q
  omega

theorem paid (pos:0<grand u) (bound:N≤128*grand u) (keys:x.book.cs.length≤2*grand u)
    (r w₀:Nat) : tariff N r w₀ x ≤ 6*grand u*WordAudit.Clock.tax u r w₀ := by
  obtain ⟨d,h⟩:=log pos bound
  let G:=grand u
  let R:=WordAudit.Clock.cost r w₀
  let U:=depth (6*G)*R
  have base:5*(128+387*r+77*w₀)≤U:=Nat.mul_le_mul_right R d
  have dep:depth (6*G)*128≤U:=Nat.mul_le_mul_left _ (by unfold R WordAudit.Clock.cost;omega)
  have basic:G*640≤G*U:=Nat.mul_le_mul_left _ (by omega)
  have size:(queue x).length≤2*G:=by
    rw [queue,List.length_reverse];exact (List.length_filter_le _ _).trans keys
  have a:perCell 600 (64*N)≤5*U:=by
    unfold perCell costAt
    unfold G at dep
    omega
  have b:268+2427*r+209*w₀≤2*U:=by omega
  have p:=Nat.mul_le_mul size a
  have q:=Nat.mul_le_mul keys b
  have eq:(2*G)*(5*U)=10*(G*U):=by rw [Nat.mul_mul_mul_comm]
  have eq':(2*grand u)*(2*U)=4*(G*U):=by rw [Nat.mul_mul_mul_comm]
  rw [eq] at p
  rw [eq'] at q
  have fee:6*grand u*WordAudit.Clock.tax u r w₀=768*(G*U):=by
    change 6*G*(128*depth (6*G)*R)=_
    rw [Nat.mul_assoc 128,Nat.mul_mul_mul_comm]
  rw [fee]
  unfold tariff allowance cost ticket Flat.Trie.charge
  unfold G at *
  omega

theorem paidActual (g:Ready sc u x) (tr:Tracked u x D) (legal:u.Legal)
    (r w₀:Nat) : tariff (physical u.n) r w₀ x ≤ 6*grand u*WordAudit.Clock.tax u r w₀ := by
  have sz:=WordAudit.sizes legal
  exact paid sz.1 sz.2.2 (WordSize.tickets g tr) _ _

#print axioms paidActual
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
