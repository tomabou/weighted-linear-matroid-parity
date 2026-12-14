import PortLaneColdLaunch
import PortLaneAtPC

/-! Exact relocation of the later search after cold stack installation. -/
namespace PortLaneColdPC
open Lean.Grind PortChart ParityCode ParityRectRun
open RollKernel (Recipe)
set_option linter.unusedSectionVars false

theorem address (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (left : Program) :
    PortNativePC.beginAt a price (PortLaneColdLaunch.insert a price ++ left)=
      PortLaneColdLaunch.cursor a price+left.length := by
  rw [PortNativePC.beginAt,List.length_append,PortLaneColdLaunch.insert,Cmd.length,
    PortLaneColdLaunch.cursor,PortLaneColdLaunch.pc,Nat.add_assoc]

theorem inserted (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (left : Program) (cmd : Cmd) (done : Nat) (right : Program) :
    PortNativePC.install a price (PortLaneColdLaunch.insert a price ++ left) cmd done right =
      PortLaneColdLaunch.middle a price
        (left ++ PortNativePC.codeSite (PortLaneColdLaunch.cursor a price+left.length) cmd done ++ right) := by
  rw [PortNativePC.install,address,PortLaneColdLaunch.middle]
  simp only [List.append_assoc]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x y : Ctrl F P} {c : Cmd} {j : Nat}

theorem segment (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (h : Runs sc u c x y j) (pc : x.pc=PortLaneColdLaunch.cursor a price+left.length) :
    ∃ i, Segment (PortController.step (PortTracked.body a price reject ret
      (PortLaneColdLaunch.middle a price
        (left ++ PortNativePC.codeSite (PortLaneColdLaunch.cursor a price+left.length) c done ++ right))
        gap tail) sc u) x (jump y done) i ∧ i≤j+1 := by
  have g := PortNativePC.segment a price reject ret done
    (PortLaneColdLaunch.insert a price ++ left) right gap tail h (pc.trans (address a price left).symm)
  simpa only [inserted] using g

#print axioms segment
end PortLaneColdPC
