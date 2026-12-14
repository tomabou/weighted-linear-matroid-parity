import PortChartBoot

/-! At the physical startup boundary, the exact phase-two chart, signed endpoint prices, empty buffered store, and complete identity directory are now present simultaneously. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table} {price : Cmd} {C : Nat}

def readyBody (t : Table) (price : Cmd) : Program :=
  frontBody t price ++ StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price))

structure Fresh (t : Table) (D : Job F P) (y : Ctrl F P) : Prop where
  signed : Signed D y
  result : y.result=D.x.result
  live : StencilRankLayout.Live t (FiveStore.initial (phase2 D.u D.d).M)
    D.N (FiveBound.width D.u.n) (tape y)
  indexed : StencilIndexState.Indexed t D.N (FiveBound.width D.u.n)
    (StencilStartup.directory t D.u.n) (tape y)
  ptr : StencilStartup.directory t D.u.n=y.index (StencilPort.header t+5)+D.N
  base : y.index (StencilPort.header t+1)=D.base
  data : ∀ i<D.N, ∀ j<D.N, y.field (D.base+i*D.N+j)=(phase2 D.u D.d).M i j

theorem freshEnd (t : Table) (price : Cmd) :
    addr (readyBody t price)=addr (frontBody t price)+StencilCode.size (StencilStartup.cmd t) := by
  rw [addr,readyBody,List.length_append,StencilCode.length,←Nat.add_assoc];rfl

theorem Placed.fresh (p : Placed t D x) {y : RollCode.Tape F}
    (o : StencilInit.Output t D.u.n D.base (phase2 D.u D.d).M (tape x) y)
    (pc : Nat) : Fresh t D (RollCode.pack x y pc) := by
  refine ⟨p.signed.move rfl,p.result,o.live,o.indexed,o.ptr,o.base,?_⟩
  intro i hi j hj
  have upper : D.base+i*D.N+j < D.base+D.N*D.N := D.sheet.high hi hj
  have low : 2≤D.base+i*D.N+j := by have := D.sep;omega
  exact (o.mem _ low upper).trans (p.chart.data i hi j hj)

theorem startSegment (t : Table) (price : Cmd) (back : Program)
    (p : Placed t D x) (pc : x.pc=addr (frontBody t price)) :
    ∃ y k, Segment (PortController.step (readyBody t price ++ back) D.sc D.u) x y k ∧
      k≤StencilStartup.fee D.u.n ∧ y.pc=addr (readyBody t price) ∧ Fresh t D y := by
  let front := PortController.program (frontBody t price)
  have len : front.length=addr (frontBody t price) := by
    unfold front
    rw [progEq,List.length_append];rfl
  obtain ⟨y,k,r,b,g⟩ := StencilInit.segment p.chart D.sc D.u x front back
  have e : RollCode.pack x (tape x) front.length=x := by rw [len,←pc];rfl
  rw [e,len] at r
  have prog : PortController.program (readyBody t price ++ back) =
      front ++ StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price)) ++ back := by
    rw [readyBody,progEq]
    unfold front
    rw [progEq (frontBody t price)]
    simp only [List.append_assoc]
  refine ⟨_,k,?_,b,?_,p.fresh g (addr (frontBody t price)+StencilCode.size (StencilStartup.cmd t))⟩
  · rw [PortController.step,prog]
    exact r
  · rw [freshEnd];rfl

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem resumeStart (t : Table) (price : Cmd) (C : Nat) (back : Program)
    (x : Ctrl F P) (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y j, Segment (PortController.step (readyBody t price ++ back) sc u) x y j ∧
      j ≤ (C+3000)*(u.m*(64*u.n)*(64*u.n)) ∧ y.pc=addr (readyBody t price) ∧
        Fresh t (fromResume t h l e) y := by
  obtain ⟨y,r,p⟩ := bootRun h l e pass
  obtain ⟨j,b,f⟩ := bootSegment r h.pc
    (StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price)) ++ back)
  rw [←List.append_assoc] at f
  obtain ⟨z,k,g,a,c,m⟩ := startSegment t price back (p.atPC (addr (frontBody t price))) rfl
  refine ⟨z,_,join f g,?_,c,m⟩
  have n : 64*u.n ≤ u.m*(64*u.n) := by simpa using Nat.mul_le_mul_right (64*u.n) l.1
  have u' := Nat.mul_le_mul_right (64*u.n) n
  change k≤StencilStartup.fee u.n at a
  rw [StencilStartup.fee,Nat.pow_two] at a
  rw [Nat.add_mul C] at b
  rw [Nat.add_mul C]
  omega

end PortChart
