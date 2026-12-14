import PortLaunchSample

/-! The concrete cursor for the two-bank marker and compactor, with
the actual PC, total segment length and all protected cells. The
tail is arbitrary; neither its contents nor any stored input values
are used to select the marker program. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityRectRun PortChart PortController
open TensorBlocks (Table)
open StencilPort (header)

def prec (t : Table) (price : Cmd) := readyBody t price ++ lead t price
def drawn (t : Table) (p : Program) := p ++ (paint t).emit (addr p)
def packCode (t : Table) (p : Program) :=
  (paint t).emit (addr p) ++ StencilCode.emit (PortBitmapCompact.cmd t) (addr (drawn t p))
def packedPC (t : Table) (p : Program) := addr (p ++ packCode t p)

theorem precEq (t : Table) (price : Cmd) : addr (prec t price) = entryPC t price := by
  unfold prec lead entryPC addr
  rw [List.length_append,Cmd.length,Nat.add_assoc]

theorem drawnEq (t : Table) (p : Program) : addr (drawn t p) = addr p + (paint t).size := by
  unfold drawn addr
  rw [List.length_append,Cmd.length,Nat.add_assoc]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t : Table} {D : Job F P} {x y : Ctrl F P} {price : Cmd}

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem packed (p tail : Program) (h : Decoded t D x) (pc : x.pc = addr p)
    (m : PortRelease.Archive t D.u D.d (PortPivot.phase2 D.u D.d).B x)
    (space : queueBase t D.u+2*D.N ≤ x.index (header t+1)) (empty : x.result=[]) :
    ∃ z i, Segment (step (p ++ packCode t p ++ tail) D.sc D.u) x z i ∧
      i ≤ 4300*D.u.n ∧ z.pc = packedPC t p ∧
      Window (queueBase t D.u) D.N x z ∧ Sorted t D z := by
  obtain ⟨y,v,r,e,f,s⟩ := h.compact m space empty (packedPC t p)
  let back := StencilCode.emit (PortBitmapCompact.cmd t) (addr (drawn t p)) ++ tail
  have len : (program p).length = addr p := by rw [progEq,List.length_append];rfl
  have start : jump x (program p).length=x := by rw [len,←pc];rfl
  obtain ⟨i,li,a⟩ := r (program p) back
  rw [start,len,←drawnEq] at a
  have c : Segment (step (p ++ packCode t p ++ tail) D.sc D.u) x
      (jump y (addr (drawn t p))) i := by
    rw [step,progEq]
    simpa only [step,progEq p,progEq (p ++ packCode t p ++ tail),packCode,back,List.append_assoc]
      using! a
  obtain ⟨j,b,lj⟩ := PortPivotGuard.blockRun D.sc D.u y (drawn t p) tail e
  have last : PortStencilNext.addr (PortPivotGuard.extend (drawn t p) (PortBitmapCompact.cmd t)) =
      packedPC t p := by
    change addr (drawn t p ++ StencilCode.emit (PortBitmapCompact.cmd t) (addr (drawn t p))) = _
    rw [packedPC,packCode]
    have e' : drawn t p = p ++ (paint t).emit (addr p) := rfl
    rw [e',List.append_assoc]
  rw [last] at b
  have q : Segment (step (p ++ packCode t p ++ tail) D.sc D.u)
      (jump y (addr (drawn t p))) (RollCode.pack y v (packedPC t p)) j := by
    rw [step,progEq]
    simp only [PortPivotGuard.codeAt,PortPivotGuard.extend,drawn,List.append_assoc] at b
    simp only [packCode,List.append_assoc]
    exact b
  refine ⟨_,_,join c q,?_,rfl,f,s⟩
  have := D.positive
  unfold PortBitmapCompact.fee Job.N at lj
  omega

#print axioms precEq
#print axioms drawnEq
#print axioms packed

end PortLaunch
