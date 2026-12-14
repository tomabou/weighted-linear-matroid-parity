import PortEpochBandTarget

/-! Final uncoupled physical cap-arm hook. The physical assembler depends
on the numerical restart and entry addresses only, so choosing its actual
suffix does not depend on the length of the program still being placed. -/
namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Job addr)
open StencilPort (header)
open RollKernel (Recipe)
open PortChart.PriceBank (program)
open PortTracked (body)
open PortEpoch.Physical.Fixed (landing assembled)
set_option maxRecDepth 7900

variable {K reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

def HotAssembly (a : Recipe .rect (2*K) (4*K+1)) (reject ret : Nat)
    (wide : 128≤header a.tab) (emitHot : Nat→Nat→Program) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (mid gap tail site start : Program) (final hot : Nat),
    SetDown (emitHot (addr start)) (body a program reject ret mid gap tail) hot →
    BandHot a D.sc D.u program reject ret mid gap tail site final (closeFuel a) 0
      (closeExtra a) start hot wide

theorem hotFromAssembly (wide : 128≤header a.tab) {emitHot : Nat→Nat→Program}
    (impl : HotAssembly a reject ret wide emitHot) :
    HotHandler a reject ret (closeFuel a) 0 (closeExtra a) wide := by
  dsimp only [HotHandler]
  intro p₁ base
  let act := Chill.activate a.tab
  let restart := whereStart a.tab (PortReplayAt.place act base 0)
  refine ⟨emitHot restart,?_⟩
  intro tail installed F P _ _ _ _ _ _ _ _ _ _ D
  apply impl F P D
  rw [coldPC]
  exact installed

theorem targetAssembly (h : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret : Nat) (wide : 128≤header a.tab) (emitHot : Nat→Nat→Program),
    HotAssembly a reject ret wide emitHot) : FiveMachine.Goal := by
  apply targetHot
  intro k hk
  obtain ⟨a,r,t,wide,emitHot,res⟩:=h k hk
  exact ⟨a,r,t,wide,hotFromAssembly wide res⟩

#print axioms targetAssembly
end PortEpoch.Later.Selection

