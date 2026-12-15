import WordFieldCapDrive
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
set_option maxHeartbeats 700000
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


def receipt (sc:Scalars P) (u:Input F P) (x:Sheet F P) (τ:Ordinary.State b f₀)
    (dec:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int) :=
  match WordClockMin.first x with
  | none => index τ 31=0
  | some k => index τ 31=1 ∧ index τ 30=k ∧
      WordAudit.Clock.Cuts.Pivot sc u x true dec m (index τ 28) (index τ 29) V M

theorem receipt.keep (p:receipt sc u x σ dec m V M) (sz:Small b 31)
    (f:∀i,Small b i→28≤i→i≤31→index τ i=index σ i) :
    receipt sc u x τ dec m V M := by
  unfold receipt
  rw [f 31 sz (by decide) (by decide),f 30 (sz.down (by decide)) (by decide) (by decide),
     f 28 (sz.down (by decide)) (by decide) (by decide),f 29 (sz.down (by decide)) (by decide) (by decide)]
  exact p

def flag (pc:Nat) : List Code := [.ordinary (.lit (.reg 31) 1),.ordinary (.jump (pc+3)),.ordinary (.lit (.reg 31) 0)]

structure Marked (σ τ:Ordinary.State b f₀) : Prop where
  keep : ∀i,Small b i→i≠31→index τ i=index σ i
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem mark (L:Lines b (pc+26) (flag (pc+26)) prog) (sz:Small b 31)
    (p:parked sc u x pc (pc+28) σ dec m V M) :
    ∃τ q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,file⟩) q ∧ q≤2 ∧ τ.pc.val=pc+29 ∧
      receipt sc u x τ dec m V M ∧ Marked σ τ := by
  have cap:Small b (pc+29):=L.cap
  unfold parked receipt at *
  cases eq:WordClockMin.first x with
  | none =>
    rw [eq] at p
    let Y:=set σ 31 0
    have e:Tick C I prog ⟨σ,file⟩ (.step ⟨Y,file⟩) 1:=
      L.issue (i:=2) (op:=.lit (.reg 31) 0) (show 2<3 by decide) p rfl rfl
    exact ⟨Y,1,.one e,by decide,setpc p cap,set_ok (sz.down (by decide)),
      ⟨fun _ s n=>set_index s sz n,rfl,rfl⟩⟩
  | some k =>
    rw [eq] at p
    obtain ⟨pos,key,piv⟩:=p
    let Y:=set σ 31 1
    have e:Tick C I prog ⟨σ,file⟩ (.step ⟨Y,file⟩) 1:=
      L.issue (i:=0) (op:=.lit (.reg 31) 1) (show 0<3 by decide) pos rfl rfl
    have p₁:Y.pc.val=pc+27:=setpc pos (cap.down (by omega))
    let Z:=go Y (pc+29)
    have e':Tick C I prog ⟨Y,file⟩ (.step ⟨Z,file⟩) 1:=
      L.issue (i:=1) (op:=.jump (pc+29)) (show 1<3 by decide) p₁ rfl rfl
    have f:Marked σ Z:=⟨fun _ s n=>set_index s sz n,rfl,rfl⟩
    refine ⟨Z,2,.more e (.one e'),by decide,idx_eq cap,⟨set_ok (sz.down (by decide)),
      (f.keep 30 (sz.down (by decide)) (by decide)).trans key,?_⟩,f⟩
    rw [f.keep 28 (sz.down (by decide)) (by decide),f.keep 29 (sz.down (by decide)) (by decide)]
    exact piv
#print axioms mark
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
