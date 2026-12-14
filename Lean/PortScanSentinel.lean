import PortLanePrefixSeal
import PortScanProtected

/-! Install the control-band sentinel at an actual controller state.
No existing chart, signed price or ownership is changed. -/
namespace PortScanSentinel
open Lean.Grind PortChart ParityCode
open TensorBlocks (Table)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P} {R : Nat} {t : Table}

theorem run (wide : 128≤StencilPort.header t) (ready : PortScanArena.Arena t u R x) :
    ∃ y, Runs sc u PortLanePrefixSeal.program x y 28 ∧
      (∀ i, 100≤i → i<128 → y.index i=1) ∧
      PortScanArena.Protected t u R x y ∧ PortScanArena.Arena t u R y := by
  obtain ⟨y,trace,sentinel,keep,mem,val,res⟩ := PortLanePrefixSeal.run (sc:=sc) (u:=u) (x:=x)
  have saved : PortScanArena.Protected t u R x y :=
    ⟨fun i range _ _ => keep i (by omega),fun i _ => congrFun mem i,fun i _ _ => congrFun val i,res⟩
  exact ⟨y,trace,sentinel,saved,saved.arena ready⟩

#print axioms run
end PortScanSentinel
