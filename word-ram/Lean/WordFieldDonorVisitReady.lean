import WordFieldDonorArchiveActual

/-! Complete one actually new cut on the immutable contact sweep image:
first match, numeric pivot, actual one-based token, then one archive
write. The logical route certificate advances by the same cut. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.Reopen.Gauge
open PortChart.Exit.Reopen.Gauge.Device (query opposite)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortClip (Live Returned)
open RollKernel (Recipe)
open FiveStore (eval)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt cycle)
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more finder archiveCmd Delta reached)

set_option maxRecDepth 9200
set_option maxHeartbeats 320000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j N n l m key resume : Nat}
  {x : Ctrl F P} {S : FiveStore.Store F} {r d reserveWord : Nat→Nat} {xs : List Nat}

theorem visitNewReady (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (current : Chain H.main N c xs (j+1))
    (new : fromCut c j∈(contactAt c).x.harvest.board.new)
    (live : Live a.tab u S x) (names : ∀ i∈(more c xs).tray.axes,i<physical u.n)
    (model : agrees (more c xs).tray.M (eval S) (more c xs).tray.rows (more c xs).tray.cols)
    (raw : RawReady u (activeQuery c j) x (liveOpposite c xs j))
    (labels : Labels x d reserveWord (x.index 30) (liveOpposite c xs j))
    (pre : Start (archiveImage a front resume back) u (jump x (archiveFront front resume).length) n)
    (cn : candidate a.tab (archiveFront front resume) (failAt front)≤n)
    (deckFit : (deck (archiveFront front resume) (failAt front)).length≤n)
    (addr : pivotStart a.tab (archiveFront front resume) (failAt front)+2≤n ∧
      failAt front≤n ∧ renewPC a front resume≤n)
    (ix : x.index 25=key) (tip : (activeQuery c j).pivot<physical u.n) (km : key<m)
    (rows : ∀ i∈liveOpposite c xs j,d i<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (cfg : Const H.env) (full : atReg H.env .terms N) (cut : atReg H.env .ti j)
    (same : ∀ i∈liveOpposite c xs j,(activeQuery c j).mask i=true →
      (r (d i)=r key ↔ (activeQuery c j).target=(activeQuery c j).score i))
    (physicalAlias : ∀ i∈liveOpposite c xs j,fromAxis c (d i)=i)
    (base : Small b 36)
    (room : ∀ jj≤1,Small b
      (n+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+2)) :
    ∃ y Y S' j' p,
      Run C ⟨image b C u,weights⟩ (archiveImage a front resume back)
        (state C H (jump x (archiveFront front resume).length))
        (.step (state C Y (jump y (renewPC a front resume+1)))) p ∧
      p≤11+(liveOpposite c xs j).length*itemFee a.tab u.n+
        PortGauge.amount a u.n j'+3+(5+600*N) ∧
      agrees (visit (baseBook c) (Heritage.selector (contactAt c).x.harvest) (more c xs).tray (fromCut c j)).M
        (eval S')
        (visit (baseBook c) (Heritage.selector (contactAt c).x.harvest) (more c xs).tray (fromCut c j)).rows
        (visit (baseBook c) (Heritage.selector (contactAt c).x.harvest) (more c xs).tray (fromCut c j)).cols ∧
      j'*width u.n+FiveStore.width S'≤FiveStore.width S+1 ∧
      Returned a.tab u S' x y ∧ Delta H.main Y.main j ∧ Chain Y.main N c (xs++[fromCut c j]) j ∧ Y.aux=H.aux ∧
      (∀ reg : Reg, reg ≠ .outer → reg ≠ .inner → reg ≠ .tj → Y.env reg = H.env reg) ∧
      Start (archiveImage a front resume back) u (jump y (renewPC a front resume+1))
        (n+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+3) := by
  let ret:=renewPC a front resume
  let front₀:=archiveFront front resume
  let back₀:=[.execute false archiveCmd,.ordinary (.jump resume)]++back
  have safe := (cycle c).1.restart
  obtain ⟨y,Y,S',j',p,i,path,bill,matrix,credit,after,main,aux,sign,rankBank,token,envKeep,out,selected,inOpp,good,step⟩ :=
    actualStamped (ret:=ret) (stop:=failAt front) a C sc H weights front₀ back₀ safe.contact safe.busy new
      (reached current.orderNow) live names model raw labels pre cn deckFit addr ix tip km rows rank plane cfg.neg same base room
  have idxFit : Small b ret := (room 0 (by decide)).down (by unfold ret;have p:=addr.2.2;omega)
  have pc : (lower b C (jump y ret)).pc.val=ret := idx_eq idxFit
  have op : fetch (archiveImage a front resume back) (lower b C (jump y ret))=.execute false archiveCmd := by
    unfold fetch
    rw [pc]
    exact archiveOp _ _ _ _
  have history : finder c xs j=some i := selected
  obtain ⟨g,q,run,fee,changed,archived,keep⟩ := visitAfterPivot (C:=C) (I:=⟨image b C u,weights⟩) (pr:=archiveImage a front resume back)
    path op current cfg full cut main aux envKeep token history (physicalAlias i inOpp)
  have nx : next (lower b C (jump y ret))=lower b C (jump y (ret+1)) := by
    change go (lower b C y) ((idx b ret).val+1)=go (lower b C y) (ret+1)
    exact congrArg (fun x=>go (lower b C y) (x+1)) (idx_eq idxFit)
  rw [nx] at run
  have billed : p≤11+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+3 := bill
  refine ⟨y,{Y with main:=g},S',j',p+q,run,by omega,matrix,credit,after,changed,archived,keep,envKeep,?_⟩
  have m₀ (i : Nat) (hi : i≤n+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+2) :
      i≤n+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+3 := by omega
  have rd : Start (archiveImage a front resume back) u (jump y ret)
      (n+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+2) := step
  exact ⟨⟨by change renewPC a front resume+1≤_;have i:=addr.2.2;omega,fun i=>m₀ _ (rd.moves.2 i)⟩,
    m₀ _ rd.prog,m₀ _ rd.rows,m₀ _ rd.pairs,m₀ _ rd.columns⟩

#print axioms visitNewReady
end WordRAM.FieldCPU.DonorScan
