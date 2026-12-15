import WordSalaryBootstrap
import WordBasisFirst
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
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

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Opening
open WordBootAuxCPU (atPC)
open WordAudit (blockCount blockWidth)
open Source (Good boot seed)
open WordBootWeightSpec (weightsOK)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {A H : File b} {R W K : Nat} {weights : Nat→Int}


theorem gram (eq : A.main .gram=H.main .gram)
    (cash : Cash.Live sc H.main n r x dir) :
    Cash.Live sc A.main n r x dir := by
  refine ⟨⟨fun i m=>⟨(cash.ready.1 _ m).1,WordBootBasis.has_stays (cash.ready.1 _ m).2 eq⟩,
    cash.ready.2.1,WordBootBasis.has_stays cash.ready.2.2 eq⟩,?_⟩
  intro i mi
  unfold get;rw [eq]
  exact cash.alias i mi

def warm (p : Nat) := plan++Birth.execute (p+7)
theorem warm_length (p : Nat) : (warm p).length=55:=rfl

def charge (u : Input F P) := 23+allowance u+13000*(grand u*grand u*blockWidth (grand u))

theorem full (front tail : List Code) (pc : Small b (front.length+54))
    (ok : Good T sc u (boot T sc u)) (base : WordBootBasis.Ready ok weights K H)
    (correct : weightsOK u sc weights) (bounded : ∀j<u.g,(weights j).natAbs≤W)
    (cap : 3*(2*(u.g*W)+2)≤K) (room : Small b (9*grand u)) (space : Small b 66)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1) :
    ∃D q, Run C I (front++warm front.length++tail) (atPC σ H front.length)
        (.step (atPC σ D (front.length+55))) q ∧ q≤charge u ∧
      Birth.First ok weights K D ∧
      Cash.Live sc D.main (grand u) (free u) (seed ok).x (dirAt u) := by
  have size : 1≤grand u ∧ u.m%2=0:=by
    obtain ⟨J,_,_,_,e,_⟩:=base.2.1
    rw [←e];have:=J.start.large;unfold grand;exact ⟨by omega,J.even⟩
  have len : (front++plan).length=front.length+7:=by rw [List.length_append,length]
  obtain ⟨B,q,t,bd,_,_,ready,cash⟩:=bootstrap (C:=C) (I:=I) (σ:=σ)
    front (Birth.execute (front.length+7)++tail) (pc.down (by omega)) size.2 space
    (room.down (by omega)) ok base
  obtain ⟨D,v,r,le,first,eq⟩:=Birth.full (C:=C) (I:=I) (σ:=σ)
    (front++plan) tail (pc.down (by omega)) ok ready correct bounded cap room space safe
  rw [len] at r
  simp only [warm,List.append_assoc] at t r ⊢
  exact ⟨D,_,t.append r,by unfold charge;omega,first,gram eq cash⟩

#print axioms full

end Opening
end Salary
end WordRAM.Native.Low32

