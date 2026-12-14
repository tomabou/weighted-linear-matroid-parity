import PortEpochResources
import PortSeatFill
import PortChartGaugeYardVault
import PortChartGaugeYardExtra
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word seekFee seek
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


def point (t : Table) :=
  (((locate t ;;ₚ block [.mov 27 30]) ;;ₚ seekEnd) ;;ₚ seek t) ;;ₚ many 35 17

def pay (n : Nat) := vaultFee n+1+(2+squareFee (physical n)+2)+seekFee n+17

theorem pointRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃ y,Runs sc u (point t) x y (pay u.n) ∧ Untouched x y 10 48 ∧
      y.index 35=control t u.n+17 ∧ y.index 42=stripe u.n R := by
  obtain ⟨v,b,f,p,_⟩:=locateRun sc sp ar dim inner
  let h:=setI v 27 (v.index 30)
  have e : Runs sc u (block [.mov 27 30]) v h 1:=straight sc u v _
  have hi (i : Nat) (r : i<10 ∨ 48<i) : h.index i=x.index i :=
    (set_ne _ _ (by omega : i≠27)).trans (f.same i (by omega))
  have m : h.index 27=vault u.n R+3*(physical u.n*physical u.n) :=
    (set_eq _ _ _).trans p
  obtain ⟨y,j,o,a,_⟩:=seekEndRun sc u ((hi 1 (by decide)).trans dim) m
  have d : y.index 1=physical u.n:=(o.keep 1 (by unfold PortGauge.Trim.Yard.guard;omega)).trans ((hi 1 (by decide)).trans dim)
  obtain ⟨z,k,q,l,s⟩:=seekRun sc t u d
  have v' := manyRun sc u z 35 17
  refine ⟨setI z 35 (z.index 35+17),(((b.seq e).seq j).seq k).seq v',⟨?_,q.field.trans (o.field.trans f.field),
    q.val.trans (o.val.trans f.val),q.res.trans (o.res.trans f.res)⟩,?_,?_⟩
  · intro i r
    rw [set_ne _ _ (by omega),s i (by omega) (by omega),
      o.keep i (by unfold PortGauge.Trim.Yard.guard;omega),hi i r]
  · rw [set_eq,l]
  · rw [set_ne _ _ (by decide),s _ (by decide) (by decide),a]
    unfold stripe
    omega

structure Frame (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  ix : ∀i,i<10 ∨ 48<i → i≠control t u.n+17 →
    i<stripe u.n R ∨ stripe u.n R+physical u.n≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


#print axioms pointRun
end Cold
end PortEpoch.Later
