import PortOrderRail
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

open PortZero (ListAt Queue)

structure Track (x y : Ctrl F P) : Prop where
  high : 100≤x.index 73
  step : x.index 73≤y.index 73
  keep : ∀ i,spare i → (i<50 ∨ 53<i) → i<x.index 73 ∨ y.index 73≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Track.trans (h : Track x y) (g : Track y z) : Track x z := by
  have a := h.step
  have b := g.step
  refine ⟨h.high,by omega,?_,g.val.trans h.val,g.field.trans h.field,g.res.trans h.res⟩
  intro i l r m
  exact (g.keep i l r (by omega)).trans (h.keep i l r (by omega))

namespace Pass

theorem track (h : Pass x y i xs) : Track x y := by
  have m := h.reg
  exact ⟨h.high,by rw [h.stop];omega,fun _ l r c=>h.same _ l (by omega) c,h.val,h.field,h.res⟩

structure Placed (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (i : Nat)
    (x : Ctrl F P) : Prop extends ListAt a p row φ i x where
  past : x.index (i+1)≤x.index 73

theorem placed (h : Pass x y i (lanes a p row φ)) (ptr : x.index i=x.index 73) :
    Placed a p row φ i y := by
  have reg := h.reg
  have low := h.high
  have eq : y.index i=x.index 73 :=
    (h.same _ (by unfold spare;omega) (by omega) (by omega)).trans ptr
  refine ⟨⟨reg,by omega,by rw [eq];exact h.slots,?_⟩,Nat.le_of_eq h.mark⟩
  rw [eq,h.mark,h.stop]

theorem Placed.copy (v : Placed a p row φ i x) (g : Pass x y j xs) (lt : i<j) :
    Placed a p row φ i y := by
  have m := g.reg
  have n := g.high
  have r := v.reg
  have l : y.index i=x.index i := g.same _ (by unfold spare;omega) (by omega) (by omega)
  have e : y.index (i+1)=x.index (i+1) := g.same _ (by unfold spare;omega) (by omega) (by omega)
  have b := v.lo
  have t := v.past
  have d := g.track.step
  refine ⟨⟨r,by omega,?_,by rw [e,l,v.stop]⟩,by omega⟩
  rw [l]
  apply v.slots.copy
  intro k f p
  rw [v.stop] at t
  exact g.same k (by unfold spare;omega) (by omega) (by omega)

end Pass

def streams := fill false .plus 49 ;;ₚ fill true .plus 50 ;;ₚ fill false .idle 51 ;;ₚ fill true .idle 52

theorem batchRun (sc : Scalars P) (h : Canvas t D R a x)
    (o : Order D a) (init : x.index 73=room D.u.n R) :
    ∃ y,Runs sc D.u streams x y (164*D.N+136) ∧ Track x y ∧
      Queue a (base t D) y ∧ y.index 73≤room D.u.n R+D.N := by
  have le : x.index 73+4*D.N+2≤bank D.u.n R := by
    rw [init];unfold room bank physical Job.N;have := D.positive;omega
  obtain ⟨v,g,k⟩ := fillRun sc false .plus h o (by omega) (i:=49) (by decide)
  have vfee : v.index 73≤x.index 73+D.N := by
    rw [k.stop];exact Nat.add_le_add_left (o.size ..) _
  have hv := k.canvas h (by omega)
  obtain ⟨w,b,c⟩ := fillRun sc true .plus hv o (by omega) (i:=50) (by decide)
  have wfee : w.index 73≤v.index 73+D.N := by
    rw [c.stop];exact Nat.add_le_add_left (o.size ..) _
  have hw := c.canvas hv (by omega)
  obtain ⟨z,d,e⟩ := fillRun sc false .idle hw o (by omega) (i:=51) (by decide)
  have zfee : z.index 73≤w.index 73+D.N := by
    rw [e.stop];exact Nat.add_le_add_left (o.size ..) _
  have hz := e.canvas hw (by omega)
  obtain ⟨y,u,r⟩ := fillRun sc true .idle hz o (by omega) (i:=52) (by decide)
  have m := k.placed (h.data.start.trans init.symm)
  have q := c.placed k.mark
  have f := e.placed c.mark
  have p := r.placed e.mark
  refine ⟨y,(g.seq (b.seq (d.seq u))).mono (by omega),
    k.track.trans (c.track.trans (e.track.trans r.track)),
    ⟨(((m.copy c (by decide)).copy e (by decide)).copy r (by decide)).toListAt,
      ((q.copy e (by decide)).copy r (by decide)).toListAt,
      (f.copy r (by decide)).toListAt,p.toListAt⟩,?_⟩
  have n := PortZero.total a (base t D)
  have axes := o.all.length_eq
  rw [List.length_range] at axes
  have dim := D.dim
  rw [r.stop,e.stop,c.stop,k.stop];omega

#print axioms batchRun
end PortOrder
