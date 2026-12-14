import PortEpochCold
import PortArmBlank
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortPrefix (Book)
open PortController (grand)
open PortGauge.Reroll (control)
open BoardCalendar (Sample Log)
open PortLedger (cuts Record created)
open PortFreshPairs (demand)
open PortEpoch.Physical.Reader.Clean.Dawn (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V W : Book F P} {t : Table} {x y : Ctrl F P}
  {g : Awake t sc u V x} {E : Record} {label : Nat→Nat} {pts : List (Sample F P)}
  {l : Log F P} {xs : List Nat} {i j k n m : Nat}

namespace Cold
open PortEpoch.Physical.Reader.Clean (stripe Available Dense)
open PortGauge.Trim.Yard (vault locate locateRun vaultFee seekEnd seekEndRun squareFee)
open PortGauge.Reroll (seek seekRun seekFee controlFloor)
open PortChart.Replay (many manyRun Untouched)
open PortFreshBank (Space)
open PortScanArena (Arena)
open PortGauge.Form (fixed)
open FiveBound (width)
variable {R V₀ d N ptr : Nat} {w : Books P}

def setup (t : Table) := (point t ;;ₚ (block [.mov 12 42] ;;ₚ PortArm.Seed.putNext 35 12)) ;;ₚ PortSeat.wipe 0

theorem setupRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (floor : control t u.n+17≤R) :
    ∃ y,Runs sc u (setup t) x y (1350*mass u.n) ∧ Frame t u R x y ∧
      y.index (control t u.n+17)=stripe u.n R ∧
      ∀i<physical u.n,y.index (stripe u.n R+i)=0 := by
  obtain ⟨z,r,q,f,p⟩:=pointRun sc sp ar dim inner
  have lo:=controlFloor t u.n
  have hn:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have h : 64≤physical u.n:=by unfold physical;omega
  have lg:=Nat.mul_le_mul_left (physical u.n) h
  have st : control t u.n+17<stripe u.n R:=by unfold stripe vault;omega
  let b:=setI z 12 (z.index 42)
  have setup₀ : Runs sc u (block [.mov 12 42]) z b 1:=straight sc u z _
  have fp : b.index 35=control t u.n+17:=(set_ne _ _ (by decide)).trans f
  have zp : b.index 12=stripe u.n R:=(set_eq _ _ _).trans p
  obtain ⟨a,h₀,f₀⟩:=PortArm.Seed.putRun sc u 35 12 fp zp (by omega)
  have rr:=setup₀.seq h₀
  have ai (i : Nat) (hi : i<10 ∨ 48<i) (ne : i≠control t u.n+17) :
      a.index i=x.index i :=
    (f₀.same i (by omega) ne).trans ((set_ne _ _ (show i≠12 by omega)).trans (q.same i hi))
  have aa : a.index 12=stripe u.n R:=(f₀.same _ (by decide) (by omega)).trans zp
  obtain ⟨y,s,b',g⟩:=PortSeat.wipeRun sc u 0 (by omega) aa ((ai 1 (by decide) (by omega)).trans dim)
  refine ⟨y,((r.seq rr).seq s).mono ?_,⟨?_,b'.field.trans (f₀.field.trans q.field),b'.val.trans (f₀.val.trans q.val),b'.result.trans (f₀.res.trans q.res)⟩,?_,g⟩
  · have w:=FiveBound.width_pos hn
    have mass₀:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n) w)
    unfold pay vaultFee squareFee PortGauge.Reroll.seekFee mass
    simp only [Nat.mul_add]
    rw [←Nat.mul_assoc (physical u.n) (physical u.n) 4]
    omega
  · intro i m n l
    exact (b'.ix i (by unfold fixed;omega) l).trans (ai i m n)
  · rw [b'.ix _ (by unfold fixed;omega) (by omega)];exact f₀.wrote

#print axioms setupRun
end Cold
end PortEpoch.Later
