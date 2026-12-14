import PortOrderTrack
import PortRolePrime
/-! Recover real physical streams and both matrix-order root pointers.
The only scratch above register 96 is [R+272N,R+273N). -/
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

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

structure Bridge (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, (i<7 ∨ i=9 ∨ (22≤i ∧ i≤35) ∨ 96<i) →
    (i<room n R ∨ room n R+physical n≤i) → y.index i=x.index i
  val : ∀ i,10≤i → y.value i=x.value i
  mem : ∀ i,3≤i → y.field i=x.field i
  res : y.result=x.result

theorem Bridge.protect (h : Bridge u.n R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  refine ⟨?_,h.mem,fun _ l _=>h.val _ (by omega),h.res⟩
  intro i l _ g
  apply h.keep i (by omega)
  have bound := (PortScanArena.location u.n R).2.2
  unfold PortScanArena.dynamic at bound
  unfold room
  omega

theorem Bridge.hold (f : Bridge n R x y) (g : Hold y z) : Bridge n R x z := by
  refine ⟨?_,fun i h=>(g.val _ h).trans (f.val i h),fun i h=>(g.mem _ h).trans (f.mem i h),
    g.res.trans f.res⟩
  intro i k l
  exact (g.keep _ (by unfold PortZero.fixed;omega) (by omega)).trans (f.keep i k l)

theorem Bridge.low (f : Bridge n R x y) (b : 100≤R)
    (p : i<7 ∨ i=9 ∨ (22≤i ∧ i≤35) ∨ 96<i) (u : i<100) : y.index i=x.index i :=
  f.keep i p (.inl (by unfold room;omega))

theorem Bridge.early (f : Bridge n R x y) (l : 100≤i) (k : i<room n R) : y.index i=x.index i :=
  f.keep i (by omega) (.inl k)

theorem Bridge.words (f : Bridge n R x y) (b : 100≤R) (w : Words n R x a) :
    Words n R y a := by
  intro i m
  rw [f.keep _ (by unfold bank;omega)
    (by unfold bank room physical;omega),w i m]

theorem Plan.lowAt (h : Plan t D R a x) :
    100≤extent t D.u ∧ extent t D.u+D.N≤R := by
  have g := h.arena.above
  have := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  unfold PortFreshBank.top PortFreshBank.base at g
  change extent t D.u+D.N+1+_+8≤R at g
  exact ⟨by unfold extent positions;omega,by omega⟩

theorem shape (h : Plan t D R a x) (o : Order D a) (q : Quiet x y) (b : Begun t D R y) :
    Canvas t D R a y := by
  obtain ⟨low,below⟩ := Plan.lowAt h
  refine ⟨b.toSlots,low,below,by rw [b.atStart];unfold room;omega,?_,?_⟩
  · intro i m
    rw [q.keep _ (by unfold bank;omega)]
    exact h.words i (o.all.subset (List.mem_range.mpr m))
  intro row i m
  have iN := Nat.lt_of_lt_of_le m D.dim
  rw [q.keep _ (by omega),h.sides i iN]
  have no (r : i∈(phase2 D.u D.d).B) (c : i∈(phase2 D.u D.d).N) : False :=
    (List.pairwise_append.mp ((PortLaunch.partition D).nodup_iff.mp List.nodup_range)).2.2
      _ r _ c rfl
  unfold PortRecordStart.original PortRoster.initial
  cases row <;> by_cases r : i∈(phase2 D.u D.d).B <;> by_cases c : i∈(phase2 D.u D.d).N <;>
    first | exact False.elim (no r c) | simp [tag,side,r,c,Slot.code]

def wires (t : Table) := setup t ;;ₚ streams

structure Wired (t : Table) (D : Job F P) (R : Nat) (a : Desk F P) (x y : Ctrl F P) : Prop
    extends Bridge D.u.n R x y where
  queue : Queue a (base t D) y
  first : y.index 54=x.index (top R D.u.n-1)
  second : y.index 55=x.index (top (top R D.u.n) D.u.n-1)

theorem wire (sc : Scalars P) (wide : 128≤header t) (h : Plan t D R a x)
    (m : Manifest t D.u D.d x) (o : Order D a) (ptr : x.index 23=base t D) :
    ∃ y,Runs sc D.u (wires t) x y (929*D.N) ∧ Wired t D R a x y := by
  obtain ⟨low,below⟩ := Plan.lowAt h
  have base100 : 100≤R := by omega
  obtain ⟨v,c,q,b⟩ := setupRun sc wide h.space h.arena m h.dim ptr base100
  obtain ⟨y,r,f,g,endAt⟩ := batchRun sc (shape h o q b) o b.atStart
  have st := f.high
  have init := b.atStart
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have field (i : Nat) (k : 3≤i) : y.field i=x.field i := (congrFun f.field _).trans (q.field i k)
  refine ⟨y,(c.seq r).mono (by omega),
    ⟨?_,fun _ _=>congrFun (f.val.trans q.val) _,field,f.res.trans q.res⟩,g,?_,?_⟩
  · intro i a l
    change i<room D.u.n R ∨ room D.u.n R+D.N≤i at l
    exact (f.keep _ (by unfold spare;omega) (by omega) (by omega)).trans (q.keep i (by omega))
  · rw [f.keep 54 (by decide) (by decide) (by omega),b.rows,q.keep _ (by unfold top;omega)]
  rw [f.keep 55 (by decide) (by decide) (by omega),b.cols,q.keep _ (by unfold top;omega)]

#print axioms wire
end PortOrder
