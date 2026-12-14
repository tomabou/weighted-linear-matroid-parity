import PortOrderSpecial
/-! Single-pass bounded receiver packing in natural raw order,
excluding the two specially ordered coordinates. -/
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


def beginOps (row : Bool) (φ : Role) : List Atom :=
  [.lit 63 0,.mov 64 48,.mov 65 47,.mov 66 23,.lit 67 (code φ),.lit 68 (tag row)]
def walk : List Atom := [.inc 63,.inc 64,.inc 65,.inc 66,.inc 66]
def pulse (row : Bool) := inspect (firstReg row) (secondReg row) ;;ₚ block walk
def sweep (row : Bool) (φ : Role) :=
  block (beginOps row φ) ;;ₚ loop (.le 46 63) (pulse row)

structure Cursor (t : Table) (D : Job F P) (R : Nat) (row : Bool) (φ : Role)
    (x : Ctrl F P) (k : Nat) : Prop where
  now : x.index 63=k
  role : x.index 64=bank D.u.n R+k
  side : x.index 65=extent t D.u+k
  value : x.index 66=ptr (base t D) k
  rank : x.index 67=code φ
  lane : x.index 68=tag row

def tailAt (D : Job F P) (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (k : Nat) :=
  if need D a row φ k then [ptr p k] else []

theorem stepRest (D : Job F P) (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (k : Nat) :
    rest D a p row φ (k+1)=rest D a p row φ k++tailAt D a p row φ k := by
  simp only [rest,List.range_succ,List.filter_append,List.map_append]
  by_cases g : need D a row φ k <;> simp [tailAt,g]

theorem pulseRun (sc : Scalars P) (h : Canvas t D R a x)
    (z : Cursor t D R row φ x k) (small : k<span D.u) :
    ∃ y,Runs sc D.u (pulse row) x y 21 ∧ Emit x y (tailAt D a (base t D) row φ k) ∧
      Cursor t D R row φ y (k+1) := by
  have sideSafe : 100≤x.index 65 := by rw [z.side];have := h.low;omega
  obtain ⟨v,r,p⟩ := inspectRun sc D.u (firstReg row) (secondReg row)
      (by cases row <;> decide) (by cases row <;> decide) sideSafe h.here
  simp only [z.now,z.value,z.lane,z.rank,z.side,z.role,leftAt h,rightAt h,
    h.lane row k small,h.sense k small,codeEq] at p
  have keep : Emit x v (tailAt D a (base t D) row φ k) := p.toEmit
  refine ⟨_,r.seq (straight sc D.u v walk),?_,congrArg Nat.succ
    ((p.read _ (by decide) (by decide)).trans z.now),?_,?_,?_,
    (p.read _ (by decide) (by decide)).trans z.rank,(p.read _ (by decide) (by decide)).trans z.lane⟩
  · simp only [walk,after,act]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact keep
  · change v.index 64+1=_
    rw [p.read 64 (by decide) (by decide),z.role];omega
  · change v.index 65+1=_
    rw [p.read 65 (by decide) (by decide),z.side];omega
  change v.index 66+2=_
  rw [p.read 66 (by decide) (by decide),z.value];unfold ptr;omega

theorem sweepRun (sc : Scalars P) (row : Bool) (φ : Role) (h : Canvas t D R a x)
    (available : x.index 73+D.N≤bank D.u.n R) :
    ∃ y,Runs sc D.u (sweep row φ) x y (23*D.N+7) ∧
      Emit x y (rest D a (base t D) row φ (span D.u)) := by
  let I := fun k y => Emit x y (rest D a (base t D) row φ k) ∧ Cursor t D R row φ y k
  have start : I 0 (after sc x (beginOps row φ)) := by
    refine ⟨?_,rfl,h.data.role,h.data.side,h.data.pointer,rfl,rfl⟩
    simp only [beginOps,after,act]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact Emit.id h.here
  have testAt (k) (v : Ctrl F P) (p : I k v) :
      test v (.le 46 63) ↔ span D.u ≤ k := by
    rw [test,p.2.now,p.1.low (i:=46) (by decide) (by decide),h.data.span]
  have step (k) (small : k<span D.u) (v) (p : I k v) :
      ¬test v (.le 46 63) ∧ ∃ y,Runs sc D.u (pulse row) v y 21 ∧ I (k+1) y := by
    have c := h.during p.1 (by
      rw [p.1.stop]
      have := D.dim
      have := restBound D a (base t D) row φ k
      omega)
    obtain ⟨y,r,b,d⟩ := pulseRun sc c p.2 small
    exact ⟨by rw [testAt k v p];omega,y,r,by rw [stepRest];exact p.1.join b,d⟩
  obtain ⟨y,r,q⟩ := iterate (n:=span D.u) I start step
    (fun v p=>(testAt _ _ p).mpr (Nat.le_refl _))
  refine ⟨y,((straight sc D.u x (beginOps row φ)).seq r).mono ?_,q.1⟩
  change 6+(span D.u*23+1)≤_
  have := D.dim;omega
#print axioms sweepRun
end PortOrder
