import PortChartRelease

/-! One fixed finite prefix through the signed price release, valid for arbitrary post-boot instructions. The price implementation is the only independent argument. -/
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

def boot (t : Table) (price : Cmd) :=
  materialize (RollRoute.reserve t) (StencilPort.header t) ;;ₚ price ;;ₚ release

def frontBody (t : Table) (price : Cmd) : Program :=
  PortPivot.body [] ++ (boot t price).emit 263

def addr (before : Program) := (PortController.program []).length+before.length

theorem endPC (t : Table) (price : Cmd) : addr (frontBody t price) = 263+(boot t price).size := by
  rw [addr,frontBody,List.length_append,Cmd.length,←Nat.add_assoc]
  rfl

theorem bodyEq (p : Program) : PortPivot.body p=PortPivot.body [] ++ p := rfl
theorem progEq (p : Program) : PortController.program p=PortController.program [] ++ p := rfl
theorem entryEq (t : Table) (price : Cmd) (back : Program) :
    PortController.program (frontBody t price ++ back)=
      PortController.program (PortPivot.body []) ++ (boot t price).emit 263 ++ back := by
  rw [frontBody,progEq,progEq (PortPivot.body [])]
  simp only [List.append_assoc]

theorem Placed.atPC (p : Placed t D x) (pc : Nat) : Placed t D (jump x pc) :=
  ⟨p.chart,p.signed,p.result⟩

theorem bootSegment {k : Nat} (run : Runs sc u (boot t price) x y k) (p : x.pc=263)
    (back : Program) :
    ∃ j ≤ k, Segment (PortController.step (frontBody t price ++ back) sc u)
      x (jump y (addr (frontBody t price))) j := by
  obtain ⟨j,l,e⟩ := run (PortController.program (PortPivot.body [])) back
  have len : (PortController.program (PortPivot.body [])).length=263 := rfl
  rw [len,show jump x 263=x from by rw [←p];rfl] at e
  refine ⟨j,l,?_⟩
  rw [PortController.step,entryEq,endPC]
  exact e

def fromResume (t : Table) (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0) : Job F P :=
  ⟨sc,u,x,RollRoute.reserve t,StencilPort.header t,h,l,e⟩

def credit (C m n : Nat) := (C+2620)*(m*(64*n)*(64*n))

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem bootRun (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y, Runs sc u (boot t price) x y ((C+2394)*(u.m*(64*u.n)*(64*u.n))) ∧
      Placed t (fromResume t h l e) y := by
  let D := fromResume t h l e
  obtain ⟨w,r,p⟩ := physical D
  obtain ⟨y,s,q⟩ := readyForStencil p (t:=t) rfl rfl pass
  refine ⟨y,(r.seq s).mono ?_,q⟩
  change 2390*(D.u.m*D.N*D.N)+(C*D.N^2+4)≤(C+2394)*(D.u.m*D.N*D.N)
  have n : D.N≤D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N D.legal.1
  have b := Nat.mul_le_mul_right D.N n
  have f := Nat.mul_le_mul_left C b
  have w := D.square
  have z := D.long
  rw [Nat.pow_two,Nat.add_mul C];omega

theorem entry (t : Table) (price : Cmd) (C : Nat) (back : Program)
    (sc : Scalars P) (l : u.Legal) (e : u.m%2=0) (big : 4≤u.m)
    (pass : ∀ D : Job F P, SignedPass price C D) :
    ∃ x, ∃ h : Resume sc u x, ∃ y j, Segment (PortController.step (frontBody t price ++ back) sc u)
      u.start y j ∧ j≤credit C u.m u.n ∧ y.pc=addr (frontBody t price) ∧
        Placed t (fromResume t h l e) y := by
  obtain ⟨x,i,r,b,h⟩ := liveLarge ((boot t price).emit 263 ++ back) sc l e big
  obtain ⟨y,s,q⟩ := bootRun h l e (pass (fromResume t h l e))
  obtain ⟨j,w,v⟩ := bootSegment s h.pc back
  have first : Segment (PortController.step (frontBody t price ++ back) sc u) u.start x i := by
    change Segment (PortController.step (PortPivot.body ((boot t price).emit 263 ++ back)) sc u)
      u.start x i at r
    rw [bodyEq,←List.append_assoc] at r
    exact r
  refine ⟨x,h,_,_,join first v,?_,rfl,q.atPC _⟩
  have pos := Nat.lt_of_lt_of_le l.1 l.2.1
  have a : u.m*u.n≤u.m*(64*u.n)*(64*u.n) := by
    have g := Nat.mul_le_mul_left u.m (show u.n≤64*u.n by omega)
    exact Nat.le_trans g (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_assoc] at b
  rw [Nat.add_mul C] at w
  rw [credit,Nat.add_mul C]
  omega

end PortChart
