import WordFieldContactPivot
import PortChartGaugeDevice

/-! A guarded native gauge pivot has exactly the effect used by the
logical contact traversal, on all live row/column entries. -/
namespace WordRAM.FieldCPU.ContactSettle
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open PortChart.Exit (Books)
open PortChart.Exit (Vault)
open PortChart.Exit.Reopen.Gauge (Tray Pivot clear)
open PortChart.Exit.Reopen.Gauge.Device (first second rotate packet slots)
open FiveStore (eval)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortClip (Live Returned)
open WordRAM.FieldCPU.ContactPivot (cmd_clean)
open WordRAM.FieldCPU.ChartNative (code)

set_option maxRecDepth 8100
set_option maxHeartbeats 1200000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {b f l n k r ret : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {w : Books P} {g : Tray F}

theorem step (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (vault : Vault sc u g w) (chosen : Pivot g w k r) (live : Live a.tab u S x)
    (names : ∀i∈g.axes,i<physical u.n)
    (model : agrees g.M (eval S) g.rows g.cols)
    (input : PortGauge.Inputs u (w.sets k) (rotate w k) (first w k r) (second w k r) x)
    (pre : Start (code (PortGauge.cmd a) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : ∀j≤1,Small b (n+PortGauge.amount a u.n j+2)) :
    ∃ (y : Ctrl F P) (S' : FiveStore.Store F) (j p : Nat),
      Run C ⟨image b C u,weights⟩ (code (PortGauge.cmd a) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) p ∧
      p≤PortGauge.amount a u.n j+3 ∧
      agrees (clear g w k r).M (eval S') (clear g w k r).rows (clear g w k r).cols ∧
      j*width u.n+FiveStore.width S'≤FiveStore.width S+1 ∧
      Returned a.tab u S' x y ∧
      Start (code (PortGauge.cmd a) front ret back) u (jump y ret) (n+PortGauge.amount a u.n j+2) := by
  obtain ⟨row,col,nz⟩ := slots vault chosen
  have v : PortGauge.Valid u.n S (first w k r) (second w k r) :=
    ⟨names _ (List.mem_append_left _ row),names _ (List.mem_append_right _ col),by
      rw [←model _ row _ col]
      exact nz⟩
  obtain ⟨y,S',j,p,r,fee,event,field,ready⟩ :=
    WordRAM.FieldCPU.ContactPivot.native a C sc H weights front back live input v pre retOk room
  have keep := PortChart.Exit.Reopen.Gauge.Device.after vault chosen model event
  have cert := (FiveStoreBudget.tick_spec event).2.1
  simp only [PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] at cert
  exact ⟨y,S',j,p,r,fee,keep,cert,field,ready⟩

#print axioms step
end WordRAM.FieldCPU.ContactSettle
