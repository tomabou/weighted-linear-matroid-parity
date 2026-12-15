import PortChartPublish
import TerminalOddCheck

/-! The mathematical certificate may be for the normalized (pair-sheared) matrix, and may use the actual lexicographic price type. Project only after optimality, never by presuming entrywise dual feasibility survives an inverse shear. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open ParityTerminal (Minimum)
variable {J : Type} {B : Pairs Nat} {f : Nat → F}


omit [Field F] [DecidableEq F] in
theorem mainPrice (u : Input F P) (sc : Scalars P) (E : Pairs Nat) :
    (price (tagged sc u) E).main = price (fullCost u sc) E := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    simp only [price,List.map_cons,List.sum_cons]
    exact congrArg ((fullCost u sc e)+·) ih


theorem forgetPrice (sc : Scalars P)
    (h : Minimum (normalized u) u.rows (ordinary u ++ units u) (tagged sc u) B) :
    Minimum (normalized u) u.rows (ordinary u ++ units u) (fullCost u sc) B := by
  refine ⟨h.1,h.2.1,?_⟩
  intro use a
  have g := (ParityPrice.compare _ _).mp (h.2.2 use a)
  rw [←mainPrice,←mainPrice]
  exact g.1

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem chooseNormalized (sc : Scalars P) (even : u.m%2=0)
    (h : Minimum (normalized u) u.rows (ordinary u ++ units u) (fullCost u sc) (selected u f)) :
    u.right (answer u f (u.m/2)) := by
  have actual := PortPivot.shear_minimum (aligned even) h
  have right := SinglePortStart.finish u sc even actual
  rw [PortController.selectedDecode sc (SinglePortStart.project u sc even actual)] at right
  exact right

theorem chooseProof (sc : Scalars P) (even : u.m%2=0)
    (proof : TerminalOddCertificate.Proof (normalized u) u.rows (ordinary u ++ units u)
      (tagged sc u) (selected u f) J) :
    u.right (answer u f (u.m/2)) :=
  chooseNormalized sc even (forgetPrice sc (TerminalOddCertificate.minimum proof))

variable [DecidableEq P]

theorem chooseCertified (sc : Scalars P) (even : u.m%2=0)
    {data : TerminalOddCheck.Data Nat Nat F P J}
    (ok : TerminalOddCheck.accept (normalized u) u.rows (ordinary u ++ units u)
      (fullCost u sc) (selected u f) data=true) :
    u.right (answer u f (u.m/2)) :=
  chooseNormalized sc even (TerminalOddCheck.sound _ _ _ _ _ _ ok)

theorem chooseLex (sc : Scalars P) (even : u.m%2=0)
    {data : TerminalOddCheck.Data Nat Nat F (Lex P) J}
    (ok : TerminalOddCheck.accept (normalized u) u.rows (ordinary u ++ units u)
      (tagged sc u) (selected u f) data=true) :
    u.right (answer u f (u.m/2)) :=
  chooseNormalized sc even (forgetPrice sc (TerminalOddCheck.sound _ _ _ _ _ _ ok))

end PortChart
