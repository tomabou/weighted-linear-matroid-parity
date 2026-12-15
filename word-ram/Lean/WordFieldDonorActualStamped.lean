import WordFieldDonorStampedPivot

/-! The pivot input is the contact restart reachability certificate, not a
supplied winning axis. The matrix, physical deck, and class comparison
produce the true logical selector of the actual touched gate. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit (Books Harvest reserve rack)
open PortChart.Exit.Reopen.Gauge (Tray Reached Pivot clear visit tour)
open PortChart.Exit.Reopen.Gauge.Device (query opposite found)
open PortChart.Exit.Reopen.Gauge.Heritage (selector touchesContact)
open PortClip (Live Returned)
open FiveStore (eval)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open ForestLine.Executable (Frontline)

set_option maxRecDepth 8700
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n l k stop ret m key : Nat} {x : Ctrl F P} {g : Tray F} {w : Books P}
  {S : FiveStore.Store F} {r d pack : Nat→Nat} {s : Frontline F P} {h : Harvest F P} {ks : List Nat}

theorem actualStamped (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (sc : Scalars P)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (sound : h.Contact sc u) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (live : Live a.tab u S x) (names : ∀ j∈g.axes,j<physical u.n)
    (model : agrees g.M (eval S) g.rows g.cols)
    (raw : RawReady u (query (reserve h.board) k) x (opposite g (reserve h.board) k))
    (labels : Labels x d pack (x.index 30) (opposite g (reserve h.board) k))
    (pre : Start (stampedImage a front stop ret back) u (jump x front.length) n)
    (cn : candidate a.tab front stop≤n) (deckFit : (deck front stop).length≤n)
    (addr : pivotStart a.tab front stop+2≤n ∧ stop≤n ∧ ret≤n)
    (ix : x.index 25=key) (tip : (query (reserve h.board) k).pivot<physical u.n) (km : key<m)
    (rows : ∀ j∈opposite g (reserve h.board) k,d j<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (neg : atReg H.env .scale (-1))
    (same : ∀ j∈opposite g (reserve h.board) k,(query (reserve h.board) k).mask j=true →
      (r (d j)=r key ↔ (query (reserve h.board) k).target=(query (reserve h.board) k).score j))
    (base : Small b 36)
    (room : ∀j≤1,Small b
      (n+(opposite g (reserve h.board) k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2)) :
    ∃ y Y S' j p i, Run C ⟨image b C u,weights⟩ (stampedImage a front stop ret back)
        (state C H (jump x front.length)) (.step (state C Y (jump y ret))) p ∧
      p≤11+(opposite g (reserve h.board) k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+3 ∧
      agrees (visit (reserve h.board) (selector h) g k).M (eval S')
        (visit (reserve h.board) (selector h) g k).rows (visit (reserve h.board) (selector h) g k).cols ∧
      j*width u.n+FiveStore.width S'≤FiveStore.width S+1 ∧
      Returned a.tab u S' x y ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧
      atReg Y.env .tj (d i+1:Nat) ∧ (∀ reg : Reg, reg ≠ .outer → reg ≠ .inner → reg ≠ .tj → Y.env reg = H.env reg) ∧
      y.result=x.result ∧ selector h g k=some i ∧ i∈opposite g (reserve h.board) k ∧ Pivot g (reserve h.board) k i ∧
      Start (stampedImage a front stop ret back) u (jump y ret)
        (n+(opposite g (reserve h.board) k).length*itemFee a.tab u.n+PortGauge.amount a u.n j+2) := by
  obtain ⟨i,select,good,settled⟩:=touchesContact sound busy new reach
  obtain ⟨before,_,rfl⟩:=reach
  have v := (tour sound.vault (selector h) before).vault
  have has := (found v good.key model new).trans select
  obtain ⟨y,Y,S',j,p,path,bill,out,credit,shape,main,aux,sign,table,token,frame,step⟩:=
    stampedNative (ret:=ret) a C sc H weights front back v good live names model has raw labels pre cn deckFit
      addr ix tip km rows rank plane neg same base room
  rw [settled]
  exact ⟨y,Y,S',j,p,i,path,bill,out,credit,shape,main,aux,sign,table,token,frame,shape.result,select,List.mem_of_find?_eq_some has,good,step⟩

#print axioms actualStamped
end WordRAM.FieldCPU.DonorScan
