import PortLaunchPacking

/-! Slot-tracked startup to a scan on compacted physical axes. The
whole prefix gets *one* scan receipt, with its sorted permutation.
There is no second receipt for first computing the decoder. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityRectRun PortChart PortPrefix
open TensorBlocks (Table)
open RollKernel (Recipe)
open PortController (step join)
open PortRoute (Route)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y : Ctrl F P} {t : Table} {u : Input F P}

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def restOf (t : Table) (price : Cmd) (rest : Program) := packCode t (prec t price) ++ rest

theorem arranged (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (rest back : Program) :
    ∃ suffix, PortWeighted.body a price reject ret
      (lead a.tab price ++ restOf a.tab price rest) back =
        prec a.tab price ++ packCode a.tab (prec a.tab price) ++ suffix := by
  simp only [PortWeighted.body,PortDispatchLedger.body,PortStencilPortal.wrap,PortWeighted.front,
    PortPivotProducer.front,PortPivotGuard.extend,PortPivotGuard.test,PortWeighted.pre,
    restOf,prec,List.append_assoc]
  exact ⟨_,rfl⟩

#print axioms arranged

namespace Tracking
open PortTracked

def middle (t : Table) (price : Cmd) (rest : Program) :=
  insert t price (restOf t (debit t price) rest)
def cursor (t : Table) (price : Cmd) := packedPC t (prec t (debit t price))

structure Aligned (t : Table) (price : Cmd) (D : Job F P) (z : Ctrl F P) : Prop
    extends Sorted t D z where
  pc : z.pc = cursor t price
  tracks : Tracks t D.u (initialLabels D.u (PortPivot.phase2 D.u D.d).B) z
  space : PortChart.extent t D.u ≤ z.index (StencilPort.header t+1)

theorem advance (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (h : Resumed a.tab price D x) :
    ∃ z i, Segment (step (body a price reject ret (middle a.tab price rest) gap tail)
        D.sc D.u) x z i ∧ i ≤ 4300*D.u.n ∧ Window (queueBase a.tab D.u) D.N x z ∧
        Aligned a.tab price D z := by
  let p := debit a.tab price
  let m := middle a.tab price rest
  obtain ⟨suf,e⟩ := arranged a p reject ret rest (back a price reject ret m gap tail)
  obtain ⟨z,i,r,l,pc,f,s⟩ := packed (prec a.tab p) suf h.raw.codes
    (h.raw.pc.trans (precEq a.tab p).symm) h.archive h.queue h.empty
  rw [←e] at r
  exact ⟨z,i,r,l,f,s,pc,f.tracks h.tracks,Nat.le_trans h.space (Nat.le_of_eq f.top.symm)⟩

theorem axesReady (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (h : Start a.tab price D x) :
    ∃ z i, Segment (step (body a price reject ret (middle a.tab price rest) gap tail)
        D.sc D.u) x z i ∧ i ≤ 4940*D.u.n ∧ Aligned a.tab price D z := by
  obtain ⟨y,j,b,l,r⟩ := resumeCombined a reject ret (restOf a.tab (debit a.tab price) rest) gap tail h
  obtain ⟨z,i,g,k,_,e⟩ := advance a reject ret rest gap tail r
  exact ⟨z,_,join b g,by omega,e⟩

def arrived (t : Table) (price : Cmd) (D : Job F P) (v : Book F P) (z : Ctrl F P) : Prop :=
  ∃ w : Aligned t price D z, v=w.toSorted.log

theorem sortedRoute (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (cap : 128 ≤ c) (deg : Nat) (h : Start a.tab price D x) :
    Certified D.u.m D.u.n (initialLog D) ∧ ∃ v, size v=size (initialLog D)+1 ∧
      Route a ret (front a price reject (middle a.tab price rest))
        (back a price reject ret (middle a.tab price rest) gap tail) D.sc D.u c deg
        (initialLog D) v (diff (spent D.u.n v) (spent D.u.n (initialLog D))) x
        (arrived a.tab price D v) := by
  obtain ⟨z,i,r,lim,b⟩ := axesReady a reject ret rest gap tail h
  obtain ⟨ok,ex,st⟩ := b.toSorted.entry
  exact ⟨h.state.saved,_,st,.single ok ex (.host rfl rfl r
    (Nat.le_trans (show i ≤ 8192*D.u.n by omega)
      (b.toSorted.pay cap deg (PortDispatchLedger.kernel a D.u.n))) ⟨b,rfl⟩)⟩

#print axioms advance
#print axioms axesReady
#print axioms sortedRoute

end Tracking
end PortLaunch
