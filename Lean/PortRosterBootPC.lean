import PortRosterBoot
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Install the physical roster, fresh allocator and record initializer in the
tracked program, without introducing a fresh PC oracle or a jump.
All offsets depend only on the chosen tensor table and fixed snippets. -/
namespace PortRosterBootPC
open Lean.Grind ParityCode ParityRectRun PortChart PortTracked PortPrefix
open PortController (step join)
open PortPivot (phase2)
open PortRosterBoot (Initialized code)
open PortLaunch (prec packCode initialLog)
open TensorBlocks (Table)
open RollKernel (Recipe)
open PortRoute (Route)
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y z : Ctrl F P} {t : Table} {u : Input F P}

def before (t : Table) (price : Cmd) :=
  let p := prec t (debit t price)
  p ++ packCode t p
def codeAt (t : Table) (price : Cmd) := (code t).emit (addr (before t price))
def middle (t : Table) (price : Cmd) (rest : Program) :=
  PortLaunch.Tracking.middle t price (codeAt t price ++ rest)
def cursor (t : Table) (price : Cmd) := addr (before t price)+(code t).size

theorem placed (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (rest gap tail : Program) : ∃ suffix,
    body a price reject ret (middle a.tab price rest) gap tail =
      before a.tab price ++ codeAt a.tab price ++ rest ++ suffix := by
  simp only [body,front,middle,PortLaunch.Tracking.middle,PortLaunch.Tracking.insert,
    PortLaunch.restOf,PortDispatchLedger.body,PortStencilPortal.wrap,PortWeighted.front,
    PortPivotProducer.front,PortPivotGuard.extend,PortPivotGuard.test,PortWeighted.pre,
    before,prec,List.append_assoc]
  exact ⟨_,rfl⟩

def original (D : Job F P) := initialLabels D.u (phase2 D.u D.d).B

structure Ready (t : Table) (price : Cmd) (D : Job F P) (z : Ctrl F P) : Prop
    extends Initialized t D z where
  pc : z.pc=cursor t price

theorem launch (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (ht : D.header=StencilPort.header a.tab)
    (h : Start a.tab price D x) :
    ∃ z i, Segment (step (body a price reject ret (middle a.tab price rest) gap tail)
        D.sc D.u) x z i ∧ i ≤ 18582*D.u.n ∧ Ready a.tab price D z := by
  obtain ⟨y,i,r,b,q⟩ := PortLaunch.Tracking.axesReady a reject ret
    (codeAt a.tab price ++ rest) gap tail h
  obtain ⟨z,p,w⟩ := PortRosterBoot.run (cursor a.tab price) ht q.toSorted q.tracks
  obtain ⟨suf,pos⟩ := placed a price reject ret rest gap tail
  let s := before a.tab price
  have pc : y.pc=addr s := q.pc
  have len : (PortController.program s).length=addr s := by rw [progEq,List.length_append];rfl
  obtain ⟨j,l,g⟩ := p (PortController.program s) (rest++suf)
  rw [len,show jump y (addr s)=y from by rw [←pc];rfl] at g
  have seg : Segment (step (body a price reject ret (middle a.tab price rest) gap tail)
      D.sc D.u) y (jump z (cursor a.tab price)) j := by
    rw [step,pos]
    rw [progEq]
    rw [progEq s] at g
    simp only [codeAt,cursor,List.append_assoc,s] at g ⊢
    exact g
  exact ⟨_,_,join r seg,by omega,⟨w,rfl⟩⟩

def arrived (t : Table) (price : Cmd) (D : Job F P) (v : Book F P) (z : Ctrl F P) : Prop :=
  ∃ w : Ready t price D z, v=w.toSorted.log

theorem charged (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (cap : 320≤c) (deg : Nat)
    (ht : D.header=StencilPort.header a.tab) (h : Start a.tab price D x) :
    Certified D.u.m D.u.n (initialLog D) ∧ ∃ v, size v=size (initialLog D)+1 ∧
      Route a ret (front a price reject (middle a.tab price rest))
        (back a price reject ret (middle a.tab price rest) gap tail) D.sc D.u c deg
        (initialLog D) v (diff (spent D.u.n v) (spent D.u.n (initialLog D))) x
        (arrived a.tab price D v) := by
  obtain ⟨z,i,r,lim,b⟩ := launch a reject ret rest gap tail ht h
  obtain ⟨ok,ex,st⟩ := b.toSorted.entry
  exact ⟨h.state.saved,_,st,.single ok ex (.host rfl rfl r
    (Nat.le_trans (show i ≤ 20480*D.u.n by omega)
      (b.toInitialized.pay cap deg (PortDispatchLedger.kernel a D.u.n))) ⟨b,rfl⟩)⟩

#print axioms placed
#print axioms launch
#print axioms charged
end PortRosterBootPC
