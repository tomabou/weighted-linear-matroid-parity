import PortChartStore

/-! Execute the entire parser, auction, normalization, first two pivots, signed-price pass, permanent flags and directory setup from the unmodified input. The program may be followed by any instruction suffix. -/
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
variable {D : Job F P}

theorem seededSegment (t : Table) (price : Cmd) (back : Program)
    (p : Stock t D x) (ht : D.header=StencilPort.header t) (pc : x.pc=addr (frontBody t price)) :
    ∃ y k, Segment (PortController.step (readyBody t price ++ back) D.sc D.u) x y k ∧
      k≤StencilStartup.fee D.u.n ∧ y.pc=addr (readyBody t price) ∧ Seeded t D y := by
  let front := PortController.program (frontBody t price)
  have len : front.length=addr (frontBody t price) := by
    unfold front
    rw [progEq,List.length_append];rfl
  obtain ⟨y,k,r,b,g⟩ := StencilInit.segment p.placed.chart D.sc D.u x front back
  have e : RollCode.pack x (tape x) front.length=x := by rw [len,←pc];rfl
  rw [e,len] at r
  have prog : PortController.program (readyBody t price ++ back) =
      front ++ StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price)) ++ back := by
    rw [readyBody,progEq]
    unfold front
    rw [progEq (frontBody t price)]
    simp only [List.append_assoc]
  refine ⟨_,k,?_,b,?_,p.seeded ht g (addr (frontBody t price)+StencilCode.size (StencilStartup.cmd t))⟩
  · rw [PortController.step,prog]
    exact r
  · rw [freshEnd];rfl

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem seededStart (t : Table) (price : Cmd) (C : Nat) (back : Program)
    (x : Ctrl F P) (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y j, Segment (PortController.step (readyBody t (price ;;ₚ stamp t) ++ back) sc u) x y j ∧
      j ≤ (C+3000)*(u.m*(64*u.n)*(64*u.n)) ∧ y.pc=addr (readyBody t (price ;;ₚ stamp t)) ∧
        Seeded t (fromResume t h l e) y := by
  obtain ⟨y,r,p⟩ := stockRun h l e pass
  obtain ⟨j,b,f⟩ := bootSegment r h.pc
    (StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t (price ;;ₚ stamp t))) ++ back)
  rw [←List.append_assoc] at f
  obtain ⟨z,k,g,a,c,m⟩ := seededSegment t (price ;;ₚ stamp t) back (p.atPC (addr (frontBody t (price ;;ₚ stamp t)))) rfl rfl
  refine ⟨z,_,join f g,?_,c,m⟩
  have n : 64*u.n ≤ u.m*(64*u.n) := by simpa using Nat.mul_le_mul_right (64*u.n) l.1
  have u' := Nat.mul_le_mul_right (64*u.n) n
  change k≤StencilStartup.fee u.n at a
  rw [StencilStartup.fee,Nat.pow_two] at a
  rw [Nat.add_mul C] at b
  rw [Nat.add_mul C]
  omega

variable [DecidableEq P]

theorem fullSeeded (t : Table) (price : Cmd) (C : Nat) (back : Program) (sc : Scalars P)
    (l : u.Legal) (e : u.m%2=0) (big : 4≤u.m) (pass : UniformPrice price C) :
    ∃ x, ∃ h : Resume sc u x, ∃ y j,
      Segment (PortController.step (readyBody t (price ;;ₚ stamp t) ++ back) sc u) u.start y j ∧
      j≤preambleCost C u.m u.n ∧ y.pc=addr (readyBody t (price ;;ₚ stamp t)) ∧ Seeded t (fromResume t h l e) y := by
  obtain ⟨x,i,g,b,h⟩ := liveLarge (continuation t (price ;;ₚ stamp t) back) sc l e big
  change Segment (PortController.step (PortPivot.body (continuation t (price ;;ₚ stamp t) back)) sc u) u.start x i at g
  rw [readyEq] at g
  obtain ⟨y,j,r,c,f,q⟩ := seededStart t price C back x h l e (pass F P _)
  exact ⟨x,h,y,_,join g r,preambleBound (Nat.lt_of_lt_of_le l.1 l.2.1) b c,f,q⟩

end PortChart
