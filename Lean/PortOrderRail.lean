import PortOrderSequence
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]


def rail (row : Bool) (φ : Role) :=
  (special (firstReg row) φ ;;ₚ special (secondReg row) φ) ;;ₚ sweep row φ

theorem railRun (sc : Scalars P) (row : Bool) (φ : Role) (h : Canvas t D R a x)
    (o : Order D a) (free : x.index 73+D.N+2≤bank D.u.n R) :
    ∃ y, Runs sc D.u (rail row φ) x y (41*D.N+33) ∧
      Emit x y (lanes a (base t D) row φ) := by
  obtain ⟨l,r⟩ := inRange D row
  obtain ⟨v,g,k⟩ := specialRun sc φ h (r:=firstReg row)
    (by cases row <;> decide) (by rw [leftAt h];exact l) (by omega)
  rw [leftAt h] at k
  have m : v.index 73≤x.index 73+1 := by
    rw [k.stop]; exact Nat.add_le_add_left (oneBound ..) _
  have c := h.during k (by omega)
  obtain ⟨w,b,d⟩ := specialRun sc φ c (r:=secondReg row)
    (by cases row <;> decide) (by rw [rightAt c];exact r) (by omega)
  rw [rightAt c] at d
  have n : w.index 73≤v.index 73+1 := by
    rw [d.stop];exact Nat.add_le_add_left (oneBound ..) _
  obtain ⟨y,j,e⟩ := sweepRun sc row φ (c.during d (by omega)) (by omega)
  exact ⟨y,((g.seq b).seq j).mono (by omega),by rw [o.rail];exact (k.join d).join e⟩

structure Pass (x y : Ctrl F P) (i : Nat) (xs : List Nat) : Prop where
  high : 100≤x.index 73
  mark : y.index (i+1)=y.index 73
  stop : y.index 73=x.index 73+xs.length
  slots : Block y.index (x.index 73) xs
  reg : 49≤i ∧ i≤52
  same : ∀ j,spare j → j≠i+1 → j<x.index 73 ∨ y.index 73≤j → y.index j=x.index j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Pass.above (h : Pass x y i xs) : 100≤y.index 73 := by
  rw [h.stop];exact Nat.le_trans h.high (Nat.le_add_right ..)

theorem mark (p : Emit x y xs) (r : 49≤i ∧ i≤52) :
    Pass x (setI y (i+1) (y.index 73)) i xs := by
  have a : (setI y (i+1) (y.index 73)).index 73=y.index 73 := set_ne _ _ (by omega)
  have h := p.high
  refine ⟨h,(set_eq _ _ _).trans a.symm,a.trans p.stop,p.slots.copy ?_,r,?_,p.val,p.field,p.res⟩
  · intro j k _
    exact set_ne _ _ (by omega)
  intro j m k s
  rw [a] at s
  exact (set_ne _ _ k).trans (p.same j m s)

theorem Pass.pins (p : Pass x y i xs) (s : Slots t D R x) : Slots t D R y := by
  have a := p.reg
  have b := p.high
  exact ⟨(p.same _ (by decide) (by omega) (by omega)).trans s.dim,
    (p.same _ (by decide) (by omega) (by omega)).trans s.pointer,
    (p.same _ (by decide) (by omega) (by omega)).trans s.span,
    (p.same _ (by decide) (by omega) (by omega)).trans s.side,
    (p.same _ (by decide) (by omega) (by omega)).trans s.role,
    (p.same _ (by decide) (by omega) (by omega)).trans s.start,
    (p.same _ (by decide) (by omega) (by omega)).trans s.low,
    (p.same _ (by decide) (by omega) (by omega)).trans s.next,
    (p.same _ (by decide) (by omega) (by omega)).trans s.mate,
    (p.same _ (by decide) (by omega) (by omega)).trans s.tip⟩

theorem Pass.canvas (p : Pass x y i xs) (h : Canvas t D R a x)
    (safe : y.index 73≤bank D.u.n R) : Canvas t D R a y := by
  have lo := h.low
  have b := h.below
  have c := h.openAt
  have e := p.reg
  refine ⟨p.pins h.data,lo,b,by rw [p.stop];omega,?_,?_⟩
  · intro j m
    have w := p.above
    rw [p.same _ (by unfold spare;omega) (by omega) (by omega),h.sense j m]
  intro r j m
  have := D.dim
  rw [p.same _ (by unfold spare;omega) (by omega) (by omega)]
  exact h.lane r j m

def fill (row : Bool) (φ : Role) (i : Nat) :=
  rail row φ ;;ₚ block [.mov (i+1) 73]

theorem fillRun (sc : Scalars P) (row : Bool) (φ : Role) (h : Canvas t D R a x)
    (o : Order D a) (free : x.index 73+D.N+2≤bank D.u.n R) (reg : 49≤i ∧ i≤52) :
    ∃ y,Runs sc D.u (fill row φ i) x y (41*D.N+34) ∧
      Pass x y i (lanes a (base t D) row φ) := by
  obtain ⟨v,b,p⟩ := railRun sc row φ h o free
  exact ⟨_,b.seq (straight sc D.u v [.mov (i+1) 73]),mark p reg⟩

#print axioms fillRun
end PortOrder
