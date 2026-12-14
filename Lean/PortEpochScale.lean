import PortEpochWrite
/-! Literal signed radix-32 thresholds: use only unitW, exact ordered-group
addition and the prescribed exact halving operation. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

def twice (p : P) := p+p
def five (p : P) := twice (twice (twice (twice (twice p))))
def strip (sc : Scalars P) (p : P) := sc.half (sc.half (sc.half (sc.half (sc.half p))))

theorem undo (sc : Scalars P) (p : P) : sc.half (twice p)=p := by
  have u:=sc.halves (twice p)
  unfold twice at *
  grind only

theorem fives (sc : Scalars P) (n : Nat) : five (tag sc n)=tag sc (n+1) := by
  have z (a : Int) : twice (a • sc.unitW)=(a+a) • sc.unitW :=
    (IntModule.add_zsmul _ _ _).symm
  unfold five tag
  rw [z,z,z,z,z,Int.pow_succ]
  exact congrArg (fun j : Int => j • sc.unitW) (by omega)

theorem strips (sc : Scalars P) (n : Nat) : strip sc (tag sc (n+1))=tag sc n := by
  rw [←fives,strip,five,undo,undo,undo,undo,undo]

def unit := PortChart.one (.unitW (.reg 11))
def grows : List Atom := [.addW (.reg 11) (.reg 11) (.reg 11),.addW (.reg 11) (.reg 11) (.reg 11),
  .addW (.reg 11) (.reg 11) (.reg 11),.addW (.reg 11) (.reg 11) (.reg 11),
  .addW (.reg 11) (.reg 11) (.reg 11),.inc 30,.inc 32,.inc 32]
def grow := block grows
def start := (unit ;;ₚ block [.lit 30 0,.lit 32 0]) ;;ₚ loop (.le 13 30) grow

def prep (x : Ctrl F P) (sc : Scalars P) (n : Nat) :=
  setI (setI (setV x 11 (tag sc n)) 30 n) 32 (2*n)

theorem initRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u (unit ;;ₚ block [.lit 30 0,.lit 32 0]) x (prep x sc 0) 3 := by
  have one : Runs sc u unit x (setV x 11 sc.unitW) 1 := by
    apply Runs.op
    intro p; rfl
  have tag0 : tag sc 0=sc.unitW := by simp [tag,IntModule.one_zsmul]
  rw [prep,tag0]
  exact one.seq (straight sc u _ [.lit 30 0,.lit 32 0])

theorem growRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (n : Nat) :
    Runs sc u grow (prep x sc n) (prep x sc (n+1)) 8 := by
  let a:=prep x sc n
  let d:=after sc a grows
  have e : d=prep x sc (n+1) := by
    apply ctrlEq
    · intro i
      simp only [d,a,grows,after,act,prep,setI,setV,ParityMachine.put,
        show (32:Nat)≠30 by decide,show (30:Nat)≠32 by decide,↓reduceIte]
      split <;> (try split) <;> omega
    · rfl
    · rfl
    · funext i
      have g:=fives sc n
      simp only [five,twice] at g
      simp only [d,a,grows,after,act,prep,setI,setV,ParityMachine.put,Adr.atReg,↓reduceIte,g]
      split <;> simp_all
    · rfl
  rw [←e]
  exact straight sc u a grows

theorem startRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u start x (prep x sc (x.index 13)) (10*x.index 13+4) := by
  let I (k : Nat) (y : Ctrl F P) := y=prep x sc k
  have eq (n : Nat) : test (prep x sc n) (.le 13 30) ↔ x.index 13≤n := Iff.rfl
  obtain ⟨y,r,h⟩:=iterate (sc:=sc) (u:=u) (n:=x.index 13) (k:=8)
      (d:=.le 13 30) (body:=grow) I (show I 0 (prep x sc 0) from rfl)
      (fun n l y ey=>by
        change y=prep x sc n at ey; subst y
        refine ⟨fun h=>Nat.not_le_of_lt l ((eq n).mp h),_,growRun sc u x n,rfl⟩)
      (fun y ey=>by
        change y=prep x sc _ at ey; subst y;exact (eq _).mpr (Nat.le_refl _))
  change y=prep x sc _ at h
  subst y
  exact ((initRun sc u x).seq r).mono (by omega)

#print axioms startRun
#print axioms strips

end PortEpoch.Physical.Reader

