import PortDispatchLedger
import StencilPivotBuild
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Concatenate actual instruction blocks into one controller prefix.
The guard is one machine instruction, not a branch resolved by proof.
-/
namespace PortPivotGuard
open Lean.Grind StencilCode ParityRectRun ParityCode
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)

def extend (p : Program) (c : Cmd) := p ++ emit c (addr p)
def test (p : Program) (reject : Nat) := p ++ [.iszero (.reg 1) reject]
def codeAt (p tail : Program) := (PortController.program [] ++ p) ++ tail

theorem extPos (p : Program) (c : Cmd) : addr (extend p c)=addr p+size c := by
  rw [extend,addr,addr,List.length_append,StencilCode.length,Nat.add_assoc]

theorem testPos (p : Program) (reject : Nat) : addr (test p reject)=addr p+1 := by
  simp [test,addr,Nat.add_assoc]

theorem extEq (p tail : Program) (c : Cmd) :
    codeAt (extend p c) tail=codeAt p (emit c (addr p)++tail) := by
  simp only [codeAt,extend,List.append_assoc]

theorem testEq (p tail : Program) (reject : Nat) :
    codeAt (test p reject) tail=codeAt p (Inst.iszero (.reg 1) reject::tail) := by
  simp only [codeAt,test,List.append_assoc,List.cons_append,List.nil_append]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y : Tape F} {m k : Nat} {c : Cmd} (sc : Scalars P) (u : Input F P)
  (ctrl : Ctrl F P) (p tail : Program)

theorem blockRun (e : Runs c x y m) :
    ∃ j, Segment (code (codeAt (extend p c) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (addr (extend p c))) j ∧ j≤m := by
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl (PortController.program [] ++ p) tail
  rw [extPos]
  refine ⟨j,?_,l⟩
  simpa only [codeAt,extend,List.length_append,List.append_assoc,addr] using g

theorem zero (reject : Nat) (h : x.mem 1=0) :
    Segment (code (codeAt (test p reject) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl x reject) 1 := by
  rw [testEq]
  apply Segment.go _ (.stay _)
  rw [codeAt,code,QuadDetCompiler.fetch (by simp only [pack,addr,List.length_append])]
  simp only [decode,Adr.atReg,pack,h,if_true]

theorem nonzero (reject : Nat) (h : x.mem 1≠0) :
    Segment (code (codeAt (test p reject) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl x (addr (test p reject))) 1 := by
  rw [testPos,testEq]
  apply Segment.go _ (.stay _)
  rw [codeAt,code,QuadDetCompiler.fetch (by simp only [pack,addr,List.length_append])]
  simp only [decode,Adr.atReg,pack,h,if_false]

def suffix (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program) :=
  PortStencilPortal.site (PortDispatch.cmd a) (addr front) ret ++ back

theorem installed (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program) :
    PortController.step (PortDispatchLedger.body a ret front back) sc u =
      code (codeAt front (suffix a ret front back)) sc u := by
  simp only [PortController.step,PortDispatchLedger.body,PortStencilPortal.wrap_eq,
    codeAt,suffix,addr,List.length_append,List.append_assoc]

#print axioms blockRun
#print axioms zero
#print axioms nonzero
#print axioms installed
end PortPivotGuard
