import WordFieldPullLoop
namespace WordRAM.FieldCPU.Pull
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

def fee (u : Input F P) := 5+price (count u)

structure Picked (x y : Ctrl F P) (xs : List Nat) : Prop where
  fixed : ∀j,j≠6→j≠7→j≠8→j≠9→j<x.index 5→y.index j=x.index j
  same : y.result=x.result
  first : y.index 6=x.index 5
  endAt : y.index 7=x.index 5+xs.length
  stored : Terminal.cells y.index (x.index 5) xs

variable (layout : Site q pc)
include layout

theorem enter (pos : x.pc=pc) :
    ∃y, Segment (ParityCode.code (erase q) sc u) x y 4 ∧ y.pc=pc+4 ∧
      y.index 6=x.index 5 ∧ y.index 7=x.index 5 ∧ y.index 8=x.index 4 ∧ y.index 9=x.index 3 ∧
      (∀j,j≠6→j≠7→j≠8→j≠9→y.index j=x.index j) ∧ y.result=x.result := by
  let a:=ParityRectRun.idx x (pc+1) 6 (x.index 5)
  let b:=ParityRectRun.idx a (pc+2) 7 (a.index 5)
  let c:=ParityRectRun.idx b (pc+3) 8 (b.index 4)
  let d:=ParityRectRun.idx c (pc+4) 9 (c.index 3)
  have s0 : ParityCode.code (erase q) sc u x=.step a := by
    rw [ParityCode.code,pos,erased,show q.getD pc (.ordinary .abort)=(codeAt pc).getD 0 _ from layout 0 (by decide)]
    change ParityCode.decode sc u x (.mov (.reg 6) (.reg 5))=_
    simp [ParityCode.decode,Adr.atReg,pos,a,ParityRectRun.idx]
  have s1 : ParityCode.code (erase q) sc u a=.step b := by
    rw [ParityCode.code,show a.pc=pc+1 from rfl,erased,layout 1 (by decide)];rfl
  have s2 : ParityCode.code (erase q) sc u b=.step c := by
    rw [ParityCode.code,show b.pc=pc+2 from rfl,erased,layout 2 (by decide)];rfl
  have s3 : ParityCode.code (erase q) sc u c=.step d := by
    rw [ParityCode.code,show c.pc=pc+3 from rfl,erased,layout 3 (by decide)];rfl
  refine ⟨_,.go s0 (.go s1 (.go s2 (.go s3 (.stay _)))),rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro j h₀ h₁ h₂ h₃
  simp [a,b,c,d,ParityRectRun.idx,ParityMachine.put,h₀,h₁,h₂,h₃]

theorem gather (sc : Scalars P) (st : Start q u x n) (pos : x.pc=pc)
    (h : Banked H α d (count u))
    (zero : x.index 2=0) (cur : x.index 4=count u)
    (dbl : x.index 3=2*count u) (lo : 12≤x.index 5) (cap : Small b (n+fee u)) :
    ∃ (y : Ctrl F P) (L : File b) (j : Nat), j≤fee u ∧ y.pc=pc+14 ∧
      Picked x y (keys α (count u)) ∧ Start q u y (n+j) ∧
      Native.Run C (env C u weights) q (state C H x) (.step (state C L y)) j := by
  obtain ⟨a,t,p,beg,last,e,f,same,r⟩:= enter (sc:=sc) (u:=u) layout pos
  obtain ⟨pre,path⟩:= along (C:=C) (H:=H) (weights:=weights) t st (cap.down (by unfold fee;omega))
  obtain ⟨input,z,lit⟩:=warm (C:=C) (weights:=weights) layout h pre p (cap.down (by unfold fee;omega))
  obtain ⟨y,L,j,l,fy,o,sy,run⟩:=drain (C:=C) (weights:=weights) layout sc input z rfl
    ((same _ (by decide) (by decide) (by decide) (by decide)).trans zero)
    (e.trans cur) (f.trans dbl) (last.symm ▸ lo)
    (cap.down (by unfold fee;omega))
  change Step _ y (a.index 7) _ at o
  rw [last] at o
  refine ⟨_,_,4+(1+j),by unfold fee;omega,fy,⟨?_,o.same.trans r,?_,o.endAt,o.stored⟩,?_,
    path (.more lit run)⟩
  · intro i v w g k l
    exact (o.fixed i w g k l).trans (same i v w g k)
  · exact (o.fixed 6 (by decide) (by decide) (by decide) (by omega)).trans beg
  rwa [show n+(4+(1+j))=n+4+1+j by omega]

#print axioms gather
end WordRAM.FieldCPU.Pull
