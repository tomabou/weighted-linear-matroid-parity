import WordFieldCapTimed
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

def stash : List Code := [.ordinary (.mov (.reg 28) (.reg 4)),.ordinary (.mov (.reg 29) (.reg 5)),
   .ordinary (.mov (.reg 30) (.reg 14))]

def parked (sc:Scalars P) (u:Input F P) (x:Sheet F P) (pc alt:Nat)
    (τ:Ordinary.State b f₀) (dec:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int) :=
  match WordClockMin.first x with
  | none => τ.pc.val=alt
  | some k => τ.pc.val=pc+26 ∧ index τ 30=k ∧
      WordAudit.Clock.Cuts.Pivot sc u x true dec m (index τ 28) (index τ 29) V M

structure Aside (σ τ:Ordinary.State b f₀) : Prop where
  keep : ∀i,Small b i→(i<28 ∨ 30<i)→index τ i=index σ i
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem park {init:Machine b f₀} {count:Nat} (pr:Run C I prog init (.step ⟨σ,file⟩) count)
    (L:Lines b (pc+23) stash prog) (sz:Small b 30)
    (p:outcome sc u x pc alt σ dec m V M) :
    ∃τ q,Run C I prog init (.step ⟨τ,file⟩) q ∧ q≤count+3 ∧
      parked sc u x pc alt τ dec m V M ∧ Aside σ τ := by
  unfold parked outcome at *
  cases eq:WordClockMin.first x with
  | none =>
    rw [eq] at p
    exact ⟨σ,count,pr,by omega,p,⟨fun _ _ _=>rfl,rfl,rfl⟩⟩
  | some k =>
    rw [eq] at p
    obtain ⟨atPc,key,piv⟩:=p
    have room:Small b (pc+26):=L.cap
    let X:=set σ 28 (index σ 4)
    let Y:=set X 29 (index X 5)
    let Z:=set Y 30 (index Y 14)
    have a:Tick C I prog ⟨σ,file⟩ (.step ⟨X,file⟩) 1 :=
      L.issue (i:=0) (op:=.mov (.reg 28) (.reg 4)) (show 0<3 by decide) atPc rfl rfl
    have p₁:X.pc.val=pc+24:=setpc atPc (room.down (by omega))
    have z:Tick C I prog ⟨X,file⟩ (.step ⟨Y,file⟩) 1 :=
      L.issue (i:=1) (op:=.mov (.reg 29) (.reg 5)) (show 1<3 by decide) p₁ rfl rfl
    have p₂:Y.pc.val=pc+25:=setpc p₁ (room.down (by omega))
    have t:Tick C I prog ⟨Y,file⟩ (.step ⟨Z,file⟩) 1 :=
      L.issue (i:=2) (op:=.mov (.reg 30) (.reg 14)) (show 2<3 by decide) p₂ rfl rfl
    have x' (i:Nat) (si:Small b i) (ne:i≠28):index X i=index σ i:=set_index si (sz.down (by decide)) ne
    have y' (i:Nat) (si:Small b i) (ne:i≠29):index Y i=index X i:=set_index si (sz.down (by decide)) ne
    have z' (i:Nat) (si:Small b i) (ne:i≠30):index Z i=index Y i:=set_index si sz ne
    have val (i:Nat) : Small b (index σ i) := (Probe.slot σ i).isLt
    refine ⟨Z,count+3,pr.append (.more a (.more z (.one t))),by omega,⟨setpc p₂ room,?_,?_⟩,
      ⟨fun i s l=>(z' _ s (by omega)).trans ((y' _ s (by omega)).trans (x' _ s (by omega))),rfl,rfl⟩⟩
    · unfold Z
      rw [y' _ (sz.down (by decide)) (by decide),x' _ (sz.down (by decide)) (by decide),set_ok (val _),key]
    rw [z' _ (sz.down (by decide)) (by decide),z' _ (sz.down (by decide)) (by decide),
      y' _ (sz.down (by decide)) (by decide)]
    unfold Y
    rw [x' 5 (sz.down (by decide)) (by decide),set_ok (val _)]
    unfold X
    rw [set_ok (val _)]
    exact piv
#print axioms park
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
