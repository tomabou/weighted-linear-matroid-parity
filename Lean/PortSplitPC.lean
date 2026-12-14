import PortNativePC
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fixed two-exit placement in the same physical host.  The true edge
costs one instruction, the false edge costs two.  Both continuations are
chosen at link time independently of the incoming matrix. -/
namespace PortSplitPC
open Lean.Grind ParityCode ParityRectRun PortChart
open RollKernel (Recipe)
open PortController (step join)
open PortTracked (body)
open PortScanBoot (middle resume entry pre)
open PortNativePC (beginAt before position)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {l j : Nat} {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] {u : Input F P} {sc : Scalars P}
  {x y : Ctrl F P} {c : Cmd}

def chunk (p : Nat) (c : Cmd) (d : Check) (yes no : Nat) : Program :=
  c.emit p ++ [d.op yes,Inst.jump no]

def install (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program)
    (c : Cmd) (d : Check) (yes no : Nat) (right : Program) :=
  middle a price (left ++ chunk (beginAt a price left) c d yes no ++ right)

theorem placed (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret yes no : Nat) (left right gap tail : Program) (c : Cmd) (d : Check) :
    ∃ more,PortController.program
      (body a price reject ret (install a price left c d yes no right) gap tail)=
        before a price left ++ c.emit (beginAt a price left) ++ d.op yes :: Inst.jump no :: more := by
  obtain ⟨suf,h⟩ := PortRosterBootPC.placed a price reject ret
    (pre a price ++ (left ++ chunk (beginAt a price left) c d yes no ++ right)) gap tail
  refine ⟨right++suf,?_⟩
  rw [install,middle,h,before,progEq,progEq (entry a.tab price ++ pre a price ++ left)]
  simp only [PortScanBoot.entry,chunk,List.append_assoc,List.cons_append,List.nil_append]

theorem segment (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret yes no : Nat) (left right gap tail : Program) (d : Check)
    (h : Runs sc u c x y j) (pc : x.pc=beginAt a price left)
    (target : Nat) (yt : test y d→target=yes) (nt : ¬test y d→target=no) :
    ∃ i, Segment (step (body a price reject ret
      (install a price left c d yes no right) gap tail) sc u) x (jump y target) i ∧ i≤j+2 := by
  obtain ⟨more,p⟩ := placed a price reject ret yes no left right gap tail c d
  let f := before a price left
  have len : f.length=beginAt a price left := position a price left
  obtain ⟨i,lim,e⟩ := h f (d.op yes::Inst.jump no::more)
  rw [len,show jump x (beginAt a price left)=x from by rw [←pc];rfl] at e
  let g := f ++ c.emit (beginAt a price left)
  have endAt : g.length=beginAt a price left+c.size := by
    rw [show g=f++c.emit (beginAt a price left) by rfl,List.length_append,len,Cmd.length]
  classical
  by_cases b : test y d
  · have t := branchT sc u b g (Inst.jump no::more) yes
    rw [endAt] at t
    exact ⟨_,by rw [step,p,yt b];exact join e (.go t (.stay _)),by omega⟩
  have t := branchF sc u b g (Inst.jump no::more) yes
  have z := jumpTo sc u y (g++[d.op yes]) more no
  rw [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append] at z
  rw [endAt] at t z
  exact ⟨_,by rw [step,p,nt b];exact join e (.go t (.go z (.stay _))),by omega⟩

#print axioms segment
end PortSplitPC
