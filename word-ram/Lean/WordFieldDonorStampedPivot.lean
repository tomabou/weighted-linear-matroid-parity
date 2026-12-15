import WordFieldDonorAccept
import WordFieldDonorStamp
import WordFieldDonorPivotImage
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

def stampedFront (t : TensorBlocks.Table) (front : List Code) (stop : Nat) :=
  pivotPrefix t front stop++stampCode

theorem stampedLength (t : TensorBlocks.Table) (front : List Code) (stop : Nat) :
    (stampedFront t front stop).length=pivotStart t front stop+2 := by
  rw [stampedFront,List.length_append,prefixLen]
  rfl

def stampedImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (stop ret : Nat)
    (back : List Code) :=
  ChartNative.code (PortGauge.cmd a) (stampedFront a.tab front stop) ret back

theorem stampedLayout {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (stop ret : Nat)
    (back : List Code) :
    stampedImage a front stop ret back =
      loopCode a.tab front (pivotStart a.tab front stop) stop
        (stampCode++ChartNative.body (PortGauge.cmd a) (pivotStart a.tab front stop+2)++(.ordinary (.jump ret))::back) := by
  unfold stampedImage ChartNative.code
  rw [stampedLength,stampedFront,pivotPrefix,loopTail,loopTail]
  simp only [List.append_nil,List.append_assoc]

theorem stampAtImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (stop ret : Nat)
    (back : List Code) :
    StampAt (stampedImage a front stop ret back) (pivotStart a.tab front stop) := by
  let k:=pivotStart a.tab front stop
  let body:=ChartNative.body (PortGauge.cmd a) (k+2)++(.ordinary (.jump ret))::back
  have eq : stampedImage a front stop ret back=pivotPrefix a.tab front stop++(stampCode++body) := by
    unfold stampedImage ChartNative.code
    rw [stampedLength,stampedFront]
    simp only [body,k,List.append_assoc]
  have len : (pivotPrefix a.tab front stop).length=k:=prefixLen .. 
  rw [eq]
  constructor
  · change (pivotPrefix a.tab front stop++(stampCode++body)).getD k _=_
    rw [List.getD,List.getElem?_append_right (Nat.le_of_eq len),len,Nat.sub_self]
    rfl
  change (pivotPrefix a.tab front stop++(stampCode++body)).getD (k+1) _=_
  rw [List.getD,List.getElem?_append_right (show (pivotPrefix a.tab front stop).length≤k+1 by omega),len]
  rw [show k+1-k=1 by omega]
  rfl

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n l k i stop ret m key : Nat} {x : Ctrl F P} {g : Tray F} {w : Books P}
  {S : FiveStore.Store F} {r d pack : Nat→Nat}

theorem stampedNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (sc : Scalars P)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (t : Vault sc u g w) (pick : Pivot g w k i)
    (live : Live a.tab u S x) (names : ∀ j∈g.axes,j<physical u.n)
    (model : agrees g.M (eval S) g.rows g.cols)
    (has : (opposite g w k).find? ((query w k).hit S)=some i)
    (raw : RawReady u (query w k) x (opposite g w k))
    (labels : Labels x d pack (x.index 30) (opposite g w k))
    (pre : Start (stampedImage a front stop ret back) u (jump x front.length) n)
    (cn : candidate a.tab front stop≤n) (deckFit : (deck front stop).length≤n)
    (addr : pivotStart a.tab front stop+2≤n ∧ stop≤n ∧ ret≤n)
    (ix : x.index 25=key) (tip : (query w k).pivot<physical u.n) (km : key<m)
    (rows : ∀ j∈opposite g w k,d j<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (neg : atReg H.env .scale (-1))
    (same : ∀ j∈opposite g w k,(query w k).mask j=true →
      (r (d j)=r key ↔ (query w k).target=(query w k).score j))
    (base : Small b 36)
    (room : ∀j≤1,Small b
      (n+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2)) :
    ∃ y Y S' j p, Run C ⟨image b C u,weights⟩ (stampedImage a front stop ret back)
        (state C H (jump x front.length)) (.step (state C Y (jump y ret))) p ∧
      p≤11+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+3 ∧
      agrees (clear g w k i).M (eval S') (clear g w k i).rows (clear g w k i).cols ∧
      j*width u.n+FiveStore.width S'≤FiveStore.width S+1 ∧
      Returned a.tab u S' x y ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧ atReg Y.env .tj (d i+1:Nat) ∧
      (∀ reg : Reg, reg ≠ .outer → reg ≠ .inner → reg ≠ .tj → Y.env reg = H.env reg) ∧
      Start (stampedImage a front stop ret back) u (jump y ret)
        (n+(opposite g w k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2) := by
  let f₀:=stampedFront a.tab front stop
  let yes:=pivotStart a.tab front stop
  let tail:=stampCode++ChartNative.body (PortGauge.cmd a) (yes+2)++(.ordinary (.jump ret))::back
  let R₀:=(opposite g w k).length*itemFee a.tab u.n
  have le : Small b (n+R₀) := (room 0 (by decide)).down (by omega)
  have before : Start (loopCode a.tab front yes stop tail) u (jump x front.length) n := by
    rw [←stampedLayout];exact pre
  obtain ⟨z,Y,t₀,run,cost,win,obs,main,aux,scale,seen,envKeep,close⟩ :=
    loopNative (yes:=yes) (stop:=stop) a.tab C sc H weights front tail live raw labels before cn deckFit
      ⟨by have h:=addr.1;omega,addr.2.1⟩ ix tip km
      (fun j mem=>⟨names j (PortChart.Exit.Reopen.Gauge.Device.oppositeAxis mem),rows j mem⟩)
      rank plane neg same le base
  have atHit : resultPC yes stop ((opposite g w k).find? ((query w k).hit S))=yes := by
    rw [has];rfl
  rw [atHit,←stampedLayout] at run close
  have actual := obs i has
  have found := foundInputs raw.bank win has (fun j q=>(obs j q).1)
  rw [PortChart.Exit.Reopen.Gauge.Device.arrangement.1,PortChart.Exit.Reopen.Gauge.Device.arrangement.2] at found
  have size : Small b (z.index 32) := le.down (close.moves.2 32)
  have dense : Small b (d i+1) := by
    have r : z.index 32≤n+R₀ := close.moves.2 32
    rw [actual.2.1] at r
    exact (room 0 (by decide)).down (by omega)
  have fit : Small b (yes+1) := le.down (by have h:=addr.1;unfold yes at *;omega)
  have ref : labelAt (lower b C z) (.reg 32)=d i :=
    (stateIndex C (base.down (by decide)) size).trans actual.2.1
  obtain ⟨stamp,token⟩:=stampNative (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C z) (H:=Y)
    (stampAtImage a front stop ret back) fit dense ref scale
  let Z:=WordBootGate.save Y .tj (d i+1:Nat)
  have keep (r : Reg) (hr:r≠.tj) : Z.env r=Y.env r := by
    simp [Z,WordBootGate.save,bind,hr]
  have pc : f₀.length=yes+2:=stampedLength ..
  have read : Run C ⟨image b C u,weights⟩ (stampedImage a front stop ret back)
      (state C H (jump x front.length)) (.step (state C Z (jump z f₀.length))) (t₀+10) := by
    rw [pc,stateJump]
    exact run.append (by rw [stateJump];exact stamp)
  have entry : Start (ChartNative.code (PortGauge.cmd a) f₀ ret back) u (jump z f₀.length) (n+R₀) :=
    ⟨⟨by change f₀.length≤n+R₀; rw [pc];have h:=addr.1;unfold yes at *;omega,close.moves.2⟩,
      close.prog,close.rows,close.pairs,close.columns⟩
  obtain ⟨y,S',j,p,settle,bill,matrix,credits,field,done⟩ :=
    ContactSettle.step (ret:=ret) a C sc Z weights f₀ back t pick (win.returned live).buffer names model found
      entry (Nat.le_trans addr.2.2 (Nat.le_add_right ..)) (fun j hj=>room j hj)
  have init := win.returned live
  refine ⟨y,Z,S',j,t₀+10+p,read.append settle,by omega,matrix,credits,?_,main,aux,?_,?_,token,
    fun reg a b c=>(keep reg c).trans (envKeep reg a b),done⟩
  · exact ⟨field.buffer,init.frame.trans field.frame,field.value.trans init.value,field.result.trans init.result⟩
  · unfold atReg at *
    rw [keep .scale (by decide)];exact scale
  unfold atReg at *
  rw [keep .seen (by decide)];exact seen

#print axioms stampedNative
end WordRAM.FieldCPU.DonorScan
