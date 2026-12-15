import WordFieldCapFlag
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



def restore : List Code := [.ordinary (.mov (.reg 3) (.reg 32)),
   .ordinary (.mov (.reg 4) (.reg 33)),
   .ordinary (.mov (.reg 5) (.reg 34)),
   .ordinary (.mov (.reg 6) (.reg 35))]

structure Returned (σ τ:Ordinary.State b f₀) : Prop where
  keep : ∀i,Small b i→(i<3 ∨ 6<i)→index τ i=index σ i
  backed : ∀i,3≤i→i≤6→index τ i=index σ (i+29)
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem putBack (L:Lines b pc restore prog) (sz:Small b 35) (p₀:σ.pc.val=pc) :
    ∃τ,Run C I prog ⟨σ,file⟩ (.step ⟨τ,file⟩) 4 ∧ τ.pc.val=pc+4 ∧ Returned σ τ := by
  have cap:Small b (pc+4):=L.cap
  have val (i:Nat) : Small b (index σ i):=(Probe.slot σ i).isLt
  let s₁:=set σ 3 (index σ 32)
  have e0:Tick C I prog ⟨σ,file⟩ (.step ⟨s₁,file⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 3) (.reg 32)) (show 0<4 by decide) p₀ rfl rfl
  have p₁:s₁.pc.val=pc+1:=setpc p₀ (cap.down (by omega))
  have f0 (j:Nat) (s:Small b j) (l:j≠3):index s₁ j=index σ j:=set_index s (sz.down (by decide)) l
  have t0:index s₁ 3=index σ 32:=by
    unfold s₁
    rw [set_ok (val _)]
  let s₂:=set s₁ 4 (index s₁ 33)
  have e1:Tick C I prog ⟨s₁,file⟩ (.step ⟨s₂,file⟩) 1:=
    L.issue (i:=1) (op:=.mov (.reg 4) (.reg 33)) (show 1<4 by decide) p₁ rfl rfl
  have p₂:s₂.pc.val=pc+2:=setpc p₁ (cap.down (by omega))
  have f1 (j:Nat) (s:Small b j) (l:j≠4):index s₂ j=index s₁ j:=set_index s (sz.down (by decide)) l
  have t1:index s₂ 4=index σ 33:=by
    unfold s₂
    rw [f0 33 (sz.down (by decide)) (by decide),set_ok (val _)]
  let s₃:=set s₂ 5 (index s₂ 34)
  have e2:Tick C I prog ⟨s₂,file⟩ (.step ⟨s₃,file⟩) 1:=
    L.issue (i:=2) (op:=.mov (.reg 5) (.reg 34)) (show 2<4 by decide) p₂ rfl rfl
  have p₃:s₃.pc.val=pc+3:=setpc p₂ (cap.down (by omega))
  have f2 (j:Nat) (s:Small b j) (l:j≠5):index s₃ j=index s₂ j:=set_index s (sz.down (by decide)) l
  have t2:index s₃ 5=index σ 34:=by
    unfold s₃
    rw [f1 34 (sz.down (by decide)) (by decide),f0 34 (sz.down (by decide)) (by decide),set_ok (val _)]
  let s₄:=set s₃ 6 (index s₃ 35)
  have e3:Tick C I prog ⟨s₃,file⟩ (.step ⟨s₄,file⟩) 1:=
    L.issue (i:=3) (op:=.mov (.reg 6) (.reg 35)) (show 3<4 by decide) p₃ rfl rfl
  have p₄:s₄.pc.val=pc+4:=setpc p₃ (cap.down (by omega))
  have f3 (j:Nat) (s:Small b j) (l:j≠6):index s₄ j=index s₃ j:=set_index s (sz.down (by decide)) l
  have t3:index s₄ 6=index σ 35:=by
    unfold s₄
    rw [f2 35 (sz.down (by decide)) (by decide),f1 35 (sz.down (by decide)) (by decide),f0 35 (sz.down (by decide)) (by decide),set_ok (val _)]
  refine ⟨s₄,.more e0 (.more e1 (.more e2 (.one e3))),p₄,⟨?_,?_,rfl,rfl⟩⟩
  · intro i m a
    rw [f3 i m (by omega),f2 i m (by omega),f1 i m (by omega),f0 i m (by omega)]
  intro i l r
  have hi:i=3∨i=4∨i=5∨i=6:=by omega
  rcases hi with rfl|rfl|rfl|rfl
  · rw [f3 3 (sz.down (by decide)) (by decide),f2 3 (sz.down (by decide)) (by decide),f1 3 (sz.down (by decide)) (by decide),t0]
  · rw [f3 4 (sz.down (by decide)) (by decide),f2 4 (sz.down (by decide)) (by decide),t1]
  · rw [f3 5 (sz.down (by decide)) (by decide),t2]
  · rw [t3]

#print axioms putBack
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
