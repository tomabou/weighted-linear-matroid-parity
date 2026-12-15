import WordFieldDebtScan
namespace WordRAM.FieldCPU.Debt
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

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

def fork (yes no : Nat) : List Code :=
  [.ordinary (.le (.reg 14) (.reg 15) yes),.ordinary (.jump no)]


variable {yes no m : Nat}
theorem split (C : Codec F f) (weights : Ix b→Word b) (sc : Scalars P)
    (pos : x.pc=pc)
    (p : q.getD pc (.ordinary .abort)=.ordinary (.le (.reg 14) (.reg 15) yes))
    (l : q.getD (pc+1) (.ordinary .abort)=.ordinary (.jump no))
    (debt : x.index 14=m+2) (two : x.index 15=2)
    (st : Start q u x n) (cap : Small b (n+2)) :
    let y:=jump x (if m=0 then yes else no)
    ∃i,i≤2 ∧ Start q u y (n+i) ∧ Native.Run C (env C u weights) q (state C H x) (.step (state C H y)) i := by
  intro y
  have path : ∃i,i≤2 ∧ Segment (ParityCode.code (erase q) sc u) x y i ∧ 0<i := by
    by_cases eq : m=0
    · have s : ParityCode.code (erase q) sc u x=.step y := by
        rw [ParityCode.code,pos,erased,p]
        change ParityCode.decode sc u x (.le (.reg 14) (.reg 15) yes)=_
        simp [ParityCode.decode,Adr.atReg,debt,two,eq,jump,y]
      exact ⟨1,by decide,.go s (.stay _),by decide⟩
    let a:=jump x (pc+1)
    have s : ParityCode.code (erase q) sc u x=.step a := by
      rw [ParityCode.code,pos,erased,p]
      change ParityCode.decode sc u x (.le (.reg 14) (.reg 15) yes)=_
      simp [ParityCode.decode,Adr.atReg,debt,two,eq,jump,a,pos]
    have f : ParityCode.code (erase q) sc u a=.step y := by
      rw [ParityCode.code,show a.pc=pc+1 from rfl,erased,l]
      simp only [y,ite_eq_right eq];rfl
    exact ⟨2,by decide,.go s (.go f (.stay _)),by decide⟩
  obtain ⟨i,e,h,gt⟩:=path
  suffices gen : ∀ {x y : Ctrl F P} {n i : Nat},
      Segment (ParityCode.code (erase q) sc u) x y i → 0<i →
      Start q u x n → Small b (n+i) →
      Start q u y (n+i) ∧ Native.Run C (env C u weights) q (state C H x) (.step (state C H y)) i by
    exact ⟨i,e,gen h gt st (cap.down (by omega))⟩
  intro x y n i h gt pre room
  induction h generalizing n with
  | stay => contradiction
  | @go x y z i s tail ih =>
    have fit:=room.down (Nat.le_add_right ..)
    have size : Size b u x:=⟨fit.down pre.rows,fit.down pre.pairs,fit.down pre.columns,fit.down pre.moves.1,
      fun i=>fit.down (pre.moves.2 i)⟩
    have t:=FieldCPU.single (weights:=weights) (H:=H) (C:=C) s size (fit.down pre.prog)
    have ny : Start q u y (n+1) :=
      (Pull.along (C:=C) (H:=H) (weights:=weights) (.go s (.stay _)) pre (room.down (by omega))).1
    cases Nat.eq_zero_or_pos i with
    | inl p =>
      subst i;cases tail
      exact ⟨ny,.one t⟩
    | inr p =>
      obtain ⟨a,r⟩:=ih p ny (room.down (by omega))
      exact ⟨by rw [show n+(i+1)=n+1+i by omega];exact a,
        by rw [Nat.add_comm i 1];exact .more t r⟩

#print axioms split
end WordRAM.FieldCPU.Debt
