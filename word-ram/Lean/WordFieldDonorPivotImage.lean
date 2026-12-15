import WordFieldDonorAccept
import PortChartGaugeSeek

/-! Real donor selection and the numeric pivot occupy one code image.
The found edge is the only source of the operative row and column. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge.Seek (Query)
open PortChart.Exit (Books Vault)
open PortChart.Exit.Reopen.Gauge (Tray Pivot clear)
open PortChart.Exit.Reopen.Gauge.Device (query first second rotate opposite)
open PortClip (Live Returned)
open FiveStore (eval)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open RollKernel (Recipe)

set_option maxRecDepth 8700
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

def pivotStart (t : TensorBlocks.Table) (front : List Code) (stop : Nat) :=
  candidate t front stop+9

def pivotPrefix (t : TensorBlocks.Table) (front : List Code) (stop : Nat) :=
  loopCode t front (pivotStart t front stop) stop []

theorem prefixLen (t : TensorBlocks.Table) (front : List Code) (stop : Nat) :
    (pivotPrefix t front stop).length=pivotStart t front stop := by
  rw [pivotPrefix,loopTail]
  simp [pivotStart,candidate,decideAt,ChartNative.body,(PortGauge.Seek.scan t).length,
    DonorClass.decideCode,DonorClass.priceCode,DonorGuard.code,Nat.add_assoc]

def pivotImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (stop ret : Nat)
    (back : List Code) :=
  ChartNative.code (PortGauge.cmd a) (pivotPrefix a.tab front stop) ret back

theorem pivotLayout {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (stop ret : Nat)
    (back : List Code) :
    pivotImage a front stop ret back =
      loopCode a.tab front (pivotStart a.tab front stop) stop
        (ChartNative.body (PortGauge.cmd a) (pivotStart a.tab front stop)++(.ordinary (.jump ret))::back) := by
  unfold pivotImage ChartNative.code
  rw [prefixLen,pivotPrefix,loopTail,loopTail]
  simp only [List.append_nil,List.append_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n l k i stop ret m key : Nat} {x : Ctrl F P} {g : Tray F} {w : Books P}
  {S : FiveStore.Store F} {r d pack : Nat→Nat}

theorem pivotNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (sc : Scalars P)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (t : Vault sc u g w) (pick : Pivot g w k i)
    (live : Live a.tab u S x) (names : ∀ j∈g.axes,j<physical u.n)
    (model : agrees g.M (eval S) g.rows g.cols)
    (has : (opposite g w k).find? ((query w k).hit S)=some i)
    (raw : RawReady u (query w k) x (opposite g w k))
    (labels : Labels x d pack (x.index 30) (opposite g w k))
    (pre : Start (pivotImage a front stop ret back) u (jump x front.length) n)
    (cn : candidate a.tab front stop≤n) (deckFit : (deck front stop).length≤n)
    (addr : pivotStart a.tab front stop≤n ∧ stop≤n ∧ ret≤n)
    (ix : x.index 25=key) (tip : (query w k).pivot<physical u.n) (km : key<m)
    (rows : ∀ j∈opposite g w k,d j<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (neg : atReg H.env .scale (-1))
    (same : ∀ j∈opposite g w k,(query w k).mask j=true →
      (r (d j)=r key ↔ (query w k).target=(query w k).score j))
    (base : Small b 36)
    (room : ∀j≤1,Small b
      (n+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2)) :
    ∃ y Y S' j p, Run C ⟨image b C u,weights⟩ (pivotImage a front stop ret back)
        (state C H (jump x front.length)) (.step (state C Y (jump y ret))) p ∧
      p≤1+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+3 ∧
      agrees (clear g w k i).M (eval S') (clear g w k i).rows (clear g w k i).cols ∧
      j*width u.n+FiveStore.width S'≤FiveStore.width S+1 ∧
      Returned a.tab u S' x y ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧
      Start (pivotImage a front stop ret back) u (jump y ret)
        (n+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2) := by
  let f₀:=pivotPrefix a.tab front stop
  let yes:=pivotStart a.tab front stop
  let tail:=ChartNative.body (PortGauge.cmd a) yes++(.ordinary (.jump ret))::back
  let R₀:=(opposite g w k).length*itemFee a.tab u.n
  have le : Small b (n+R₀) := (room 0 (by decide)).down (by omega)
  have before : Start (loopCode a.tab front yes stop tail) u (jump x front.length) n := by
    rw [←pivotLayout];exact pre
  obtain ⟨z,Y,t₀,run,cost,win,obs,main,aux,scale,seen,_,close⟩ :=
    loopNative (yes:=yes) (stop:=stop) a.tab C sc H weights front tail live raw labels before cn deckFit
      ⟨addr.1,addr.2.1⟩ ix tip km
      (fun j mem=>⟨names j (PortChart.Exit.Reopen.Gauge.Device.oppositeAxis mem),rows j mem⟩)
      rank plane neg same le base
  have atHit : resultPC yes stop ((opposite g w k).find? ((query w k).hit S))=f₀.length := by
    rw [has,prefixLen];rfl
  rw [atHit,←pivotLayout] at run close
  have found := foundInputs raw.bank win has (fun j q=>(obs j q).1)
  rw [PortChart.Exit.Reopen.Gauge.Device.arrangement.1,PortChart.Exit.Reopen.Gauge.Device.arrangement.2] at found
  have entry : Start (ChartNative.code (PortGauge.cmd a) f₀ ret back) u (jump z f₀.length) (n+R₀) := close
  obtain ⟨y,S',j,p,settle,bill,matrix,credits,field,done⟩ :=
    ContactSettle.step (ret:=ret) a C sc Y weights f₀ back t pick (win.returned live).buffer names model found
      entry (Nat.le_trans addr.2.2 (Nat.le_add_right ..)) (fun j hj=>room j hj)
  have init := win.returned live
  refine ⟨y,Y,S',j,t₀+p,run.append settle,by omega,matrix,credits,?_,main,aux,scale,seen,done⟩
  exact ⟨field.buffer,init.frame.trans field.frame,field.value.trans init.value,field.result.trans init.result⟩

#print axioms pivotNative
end WordRAM.FieldCPU.DonorScan
