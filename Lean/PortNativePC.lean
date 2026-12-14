import PortNative
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Insertion of *any* raw WHILE block in the one actual scan host.
The linear prefix, entry and return are fixed before seeing the input.
All offsets account for the controller prologue, launch and arena reset.
An explicit final jump costs one additional original instruction. -/
namespace PortNativePC
open Lean.Grind ParityCode ParityRectRun PortChart
open RollKernel (Recipe)
open PortController (step join)
open PortTracked (body)
open PortScanBoot (middle resume entry pre)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {l j : Nat} {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] {u : Input F P} {sc : Scalars P}
  {x y : Ctrl F P} {c : Cmd}

def beginAt (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) :=
  resume a price+left.length

def codeSite (p : Nat) (c : Cmd) (done : Nat) := c.emit p ++ [Inst.jump done]

def install (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program)
    (c : Cmd) (done : Nat) (right : Program) :=
  middle a price (left ++ codeSite (beginAt a price left) c done ++ right)

def before (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) :=
  PortController.program (entry a.tab price ++ pre a price ++ left)

theorem position (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) :
    (before a price left).length=beginAt a price left := by
  rw [before,progEq,List.length_append,List.length_append,List.length_append,
    pre,Cmd.length,beginAt,resume,addr]
  omega

theorem placed (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program) (c : Cmd) :
    ∃ more,
      PortController.program (body a price reject ret (install a price left c done right) gap tail)=
        before a price left ++ c.emit (beginAt a price left) ++ Inst.jump done :: more := by
  obtain ⟨suf,h⟩ := PortRosterBootPC.placed a price reject ret
    (pre a price ++ (left ++ codeSite (beginAt a price left) c done ++ right)) gap tail
  refine ⟨right++suf,?_⟩
  rw [install,middle,h,before,progEq,progEq (entry a.tab price ++ pre a price ++ left)]
  simp only [PortScanBoot.entry,codeSite,List.append_assoc,List.cons_append,List.nil_append]

theorem segment (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (h : Runs sc u c x y j) (pc : x.pc=beginAt a price left) :
    ∃ i, Segment (step (body a price reject ret (install a price left c done right) gap tail)
      sc u) x (jump y done) i ∧ i≤j+1 := by
  obtain ⟨more,p⟩ := placed a price reject ret done left right gap tail c
  let f := before a price left
  have len : f.length=beginAt a price left := position a price left
  obtain ⟨i,lim,e⟩ := h f (Inst.jump done::more)
  rw [len,show jump x (beginAt a price left)=x from by rw [←pc];rfl] at e
  have tailCall := jumpTo sc u y (f ++ c.emit (beginAt a price left)) more done
  rw [List.length_append,len,Cmd.length] at tailCall
  exact ⟨_,by rw [step,p];exact join e (.go tailCall (.stay _)),by omega⟩

#print axioms position
#print axioms placed
#print axioms segment
end PortNativePC
