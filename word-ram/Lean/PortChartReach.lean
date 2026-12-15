import PortChartStart

/-! The direct PC32 and PC0 adapters use the same finite prefix and the same price/release operations. No case is rounded up to an artificial phase. -/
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

def continuation (t : Table) (price : Cmd) (back : Program) :=
  (boot t price).emit 263 ++ StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price)) ++ back

theorem readyEq (t : Table) (price : Cmd) (back : Program) :
    PortPivot.body (continuation t price back)=readyBody t price ++ back := by
  rw [bodyEq,continuation,readyBody,frontBody]
  simp only [List.append_assoc]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem resumeFromEntry (tail : Program) (sc : Scalars P) (l : u.Legal) (e : u.m%2=0)
    (big : 4≤u.m) (s : PortController.Entry sc u x) :
    ∃ z j, Segment (PortController.step (PortPivot.body tail) sc u) x z j ∧
      j ≤ 196*u.m*u.n ∧ Resume sc u z := by
  let a := branch tail
  let b := suffix a
  let c := findCode b
  let d := scanCode c
  let f := priceCode d
  obtain ⟨w,i,g,hi,h⟩ := PortController.load f sc l e s
  obtain ⟨v,j,p,hj,q⟩ := pricesLoaded d sc u l e h
  obtain ⟨y,k,r,hk,ry,_⟩ := firstScan c sc q l e
  obtain ⟨z,m,o,hm,rz,_⟩ := locateGate b sc ry l e
  obtain ⟨b',n,w',hn,s',_⟩ := PortPivot.next a sc rz l e
  obtain ⟨last,t⟩ := resume tail sc s' big
  refine ⟨_,_,join g (join p (join r (join o (join w' last)))),?_,t⟩
  have pos := Nat.mul_pos l.1 (Nat.lt_of_lt_of_le l.1 l.2.1)
  rw [Nat.mul_assoc] at hi hj hk hm hn ⊢
  omega

def preambleCost (C m n : Nat) := (C+3220)*(m*(64*n)*(64*n))

theorem preambleBound {C m n i j : Nat} (h : 0<n)
    (a : i≤220*m*n) (b : j≤(C+3000)*(m*(64*n)*(64*n))) :
    j+i≤preambleCost C m n := by
  have q : m*n ≤ m*(64*n)*(64*n) :=
    Nat.le_trans (Nat.mul_le_mul_left m (show n≤64*n by omega))
      (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_assoc] at a
  rw [Nat.add_mul C] at b
  rw [preambleCost,Nat.add_mul C]
  omega

def UniformPrice (price : Cmd) (C : Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P), SignedPass price C D

variable [DecidableEq P]

theorem fullStart (t : Table) (price : Cmd) (C : Nat) (back : Program) (sc : Scalars P)
    (l : u.Legal) (e : u.m%2=0) (big : 4≤u.m) (pass : UniformPrice price C) :
    ∃ x, ∃ h : Resume sc u x, ∃ y j,
      Segment (PortController.step (readyBody t price ++ back) sc u) u.start y j ∧
      j≤preambleCost C u.m u.n ∧ y.pc=addr (readyBody t price) ∧ Fresh t (fromResume t h l e) y := by
  obtain ⟨x,i,g,b,h⟩ := liveLarge (continuation t price back) sc l e big
  change Segment (PortController.step (PortPivot.body (continuation t price back)) sc u) u.start x i at g
  rw [readyEq] at g
  obtain ⟨y,j,r,c,f,q⟩ := resumeStart t price C back x h l e (pass F P _)
  exact ⟨x,h,y,_,join g r,preambleBound (Nat.lt_of_lt_of_le l.1 l.2.1) b c,f,q⟩

theorem startSmall (t : Table) (price : Cmd) (back : Program) (sc : Scalars P)
    (k B : Nat) (l : u.Legal) (simple : u.m%2=1 ∨ u.m=2) :
    FiveMachine.Solved (program (readyBody t price ++ back)) k (2*(B+220)) sc u := by
  rw [←readyEq]
  exact PortPivot.small _ _ k B l simple

end PortChart
