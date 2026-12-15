import WordFieldPullRead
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

def hit (k : Nat) (yes : Bool) : List Nat := if yes then [2*k] else []

def keys (α : Nat→Int) : Nat→List Nat
  | 0 => []
  | k+1 => hit k (Pulse.even (α k))++keys α k

structure Frame (x y : Ctrl F P) (p : Nat) : Prop where
  fixed : ∀ j, j≠7 → j≠8 → j≠9 → j<p → y.index j=x.index j
  same : y.result=x.result

structure Step (x y : Ctrl F P) (p : Nat) (xs : List Nat) : Prop extends Frame x y p where
  endAt : y.index 7=p+xs.length
  stored : Terminal.cells y.index p xs

theorem Step.chain {p : Nat} {xs ys : List Nat} (wx : Step x y p xs)
    (wy : Step y z (p+xs.length) ys) (lo : 12≤p) : Step x z p (xs++ys) := by
  refine ⟨⟨fun j a b c l=>(wy.fixed j a b c (by omega)).trans (wx.fixed j a b c l),
    wy.same.trans wx.same⟩,by rw [wy.endAt,List.length_append,Nat.add_assoc],?_⟩
  have go {m : Nat} {xs : List Nat} (h : Terminal.cells y.index m xs)
      (low : 12≤m) (keep : ∀j,m≤j→j<m+xs.length→z.index j=y.index j)
      (l : Terminal.cells z.index (m+xs.length) ys) :
      Terminal.cells z.index m (xs++ys) := by
    induction xs generalizing m with
    | nil => exact l
    | cons i is ih =>
      rw [List.length_cons] at keep l
      exact ⟨(keep m (by omega) (by omega)).trans h.1,
        ih h.2 (by omega) (fun j a b=>keep j (by omega) (by omega))
          (by rw [show m+1+is.length=m+(is.length+1) by omega];exact l)⟩
  exact go wx.stored lo (fun j l h=>wy.fixed j (by omega) (by omega) (by omega) h) wy.stored

variable (layout : Site q pc)
include layout


theorem down (pos : x.pc=pc+5) (zero : x.index 2=0) (cur : x.index 8=k+1)
    (dbl : x.index 9=2*(k+1)) :
    ∃ y, Segment (ParityCode.code (erase q) sc u) x y 4 ∧ y.pc=pc+9 ∧
      y.index 8=k ∧ y.index 9=2*k ∧ y.index 7=x.index 7 ∧ Frame x y (x.index 7) := by
  let a:=jump x (pc+6)
  let b:=ParityRectRun.idx a (pc+7) 8 (a.index 8-1)
  let c:=ParityRectRun.idx b (pc+8) 9 (b.index 9-1)
  let d:=ParityRectRun.idx c (pc+9) 9 (c.index 9-1)
  have s0 : ParityCode.code (erase q) sc u x=.step a := by
    rw [ParityCode.code,pos,erased,layout 5 (by decide)]
    change ParityCode.decode sc u x (.le (.reg 8) (.reg 2) (pc+14))=_
    simp [ParityCode.decode,Adr.atReg,cur,zero,pos,a,jump]
  have s1 : ParityCode.code (erase q) sc u a=.step b := by
    rw [ParityCode.code,show a.pc=pc+6 from rfl,erased,layout 6 (by decide)];rfl
  have s2 : ParityCode.code (erase q) sc u b=.step c := by
    rw [ParityCode.code,show b.pc=pc+7 from rfl,erased,layout 7 (by decide)];rfl
  have s3 : ParityCode.code (erase q) sc u c=.step d := by
    rw [ParityCode.code,show c.pc=pc+8 from rfl,erased,layout 8 (by decide)];rfl
  refine ⟨_,.go s0 (.go s1 (.go s2 (.go s3 (.stay _)))),rfl,?_,?_,rfl,⟨?_,rfl⟩⟩
  · change x.index 8-1=k;omega
  · change x.index 9-1-1=2*k;omega
  intro j h₀ h₁ h₂ _
  simp [a,b,c,d,jump,ParityRectRun.idx,ParityMachine.put,h₁,h₂]

theorem save {yes : Bool} (pos : x.pc=dest pc yes) (tag : x.index 9=2*k)
    (lo : 12≤x.index 7) :
    ∃ y i, Segment (ParityCode.code (erase q) sc u) x y i ∧ i≤3 ∧ y.pc=pc+5 ∧
      y.index 8=x.index 8 ∧ y.index 9=x.index 9 ∧ Step x y (x.index 7) (hit k yes) := by
  cases yes with
  | false =>
    change x.pc=pc+13 at pos
    have s : ParityCode.code (erase q) sc u x=.step (jump x (pc+5)) := by
      rw [ParityCode.code,pos,erased,layout 13 (by decide)];rfl
    exact ⟨_,1,.go s (.stay _),by decide,rfl,rfl,rfl,⟨⟨fun _ _ _ _ _=>rfl,rfl⟩,rfl,trivial⟩⟩
  | true =>
    change x.pc=pc+11 at pos
    let a:=ParityRectRun.idx x (pc+12) (x.index 7) (x.index 9)
    let b:=ParityRectRun.idx a (pc+13) 7 (a.index 7+1)
    let c:=jump b (pc+5)
    have s0 : ParityCode.code (erase q) sc u x=.step a := by
      rw [ParityCode.code,pos,erased,layout 11 (by decide)]
      change ParityCode.decode sc u x (.mov (.ptr 7) (.reg 9))=_
      simp [ParityCode.decode,Adr.atReg,pos,a,ParityRectRun.idx]
    have s1 : ParityCode.code (erase q) sc u a=.step b := by
      rw [ParityCode.code,show a.pc=pc+12 from rfl,erased,layout 12 (by decide)];rfl
    have s2 : ParityCode.code (erase q) sc u b=.step c := by
      rw [ParityCode.code,show b.pc=pc+13 from rfl,erased,layout 13 (by decide)];rfl
    refine ⟨_,3,.go s0 (.go s1 (.go s2 (.stay _))),by decide,rfl,?_,?_,⟨⟨?_,rfl⟩,?_,?_,trivial⟩⟩
    all_goals simp only [a,b,c,jump,ParityRectRun.idx,ParityMachine.put,hit,ite_true,List.length_cons,List.length_nil];grind

#print axioms save
end WordRAM.FieldCPU.Pull
