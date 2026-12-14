import BoardChronicleDoorTableau

namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical key
open PortBill (physical)
open PortController (grand)
open ForestLine.Executable (Frontline Desk)
open PortChart.Exit (Books)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortEpoch.Physical.Reader.Bit (Mask ownerRow)
open PortEpoch.Physical.Sparse (requestDoor)
open PortScanArena (mark)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t:Table} {u:Input F P} {R k:Nat} {x y z:Ctrl F P} {e:FiveStore.Store F}
  {rr:PortRoster.Roster} {s:Frontline F P} {w:Books P} {routes:Nat→List Nat}
  {storage:Nat→Nat→List Nat} {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat}
  {δ:Lex P} {ask:Nat→Bool} {sc:Scalars P}

open PortOwnerView (Cached AwakeView)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open Reader.Bit (quote)
open Reader.Bit.Awake (readAll access gatherFee readyList accessRun)
open PortChart.Exit (RoundInvariant)

def listCmd (t:Table) := readAll t ;;ₚ access t
def listFee (n m:Nat) := quote (physical n) m+gatherFee (physical n)+(240*physical n+112)

structure ListFrame (t:Table) (u:Input F P) (x y:Ctrl F P) : Prop extends Reader.Frame t u x y where
  keep : ∀i,i<10∨49≤i→i<queueBase t u∨queueBase t u+2*physical u.n≤i→y.index i=x.index i

theorem listRun (a : RoundInvariant sc u s w routes storage)
    (v:AwakeView s.desk d s.mark ds)
    (b:Reader.Valid t u R x e rr (w.tick s.desk s.mark δ) (d.bump δ) ds f past)
    (h:PortOwnerView.Floor x (physical u.n) R (vault u.n R) w)
    (door : x.index (PortOwnerView.index R (physical u.n)+1)=vault u.n R+8*(physical u.n*physical u.n))
    (m:k∈w.cs) (pay:w.falling s.desk s.mark k=true)
    (pin:x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k)
    (locks:PortSeat.Hooks x u.n R (w.tick s.desk s.mark δ) routes)
    (deep:PortDeep.Exact u.n R x (d.bump δ) (w.tick s.desk s.mark δ))
    (sg:PortShadow.Signed u.n R x (d.bump δ) (w.tick s.desk s.mark δ)) :
    ∃ask y,Runs sc u (listCmd t) x y (listFee u.n (w.cs.reverse.filter ask).length) ∧
      ListFrame t u x y ∧
      Tableau t u R y e rr s w routes storage (d.bump δ) ds f past δ k ask := by
  obtain ⟨ask,read,z,one,fr,fixed,size,mk,row,queue,stop,entries,mask⟩:=
    readyList a v b h m pay pin
  obtain ⟨pos,_,low,space⟩:=Reader.extentBound b.plan.space b.plan.arena
  obtain ⟨y,two,quiet,f24,f26,f41,f42,f32,f33,f34,f35,f36,f37,f38,f39,f40⟩:=
    accessRun a v (fr.ready b) m pay mk
      ((fixed _ (by unfold zeroCell;omega) (by unfold zeroCell;omega)).trans pin)
      ((fixed _ (by unfold PortOwnerView.index;omega) (by unfold PortOwnerView.index;omega)).trans door)
  have q:ListFrame t u x y := by
    have follow:∀i,i<10∨49≤i→i<queueBase t u∨queueBase t u+2*physical u.n≤i→y.index i=x.index i:=
      fun i lo hi=>(quiet.same i (by omega)).trans (fixed i lo hi)
    exact ⟨⟨⟨quiet.field.trans fr.field,quiet.res.trans fr.res,
      fun i r=>(congrFun quiet.vals i).trans (fr.prices i r)⟩,fun i p r _ _=>follow i p r⟩,follow⟩
  have far:=b.bank.space.upper
  have more:=b.bank.space.nonzero
  refine ⟨ask,y,one.seq two,q,read,(quiet.same 1 (by decide)).trans size,
    f24.trans stop,f26.trans row,f32,f33,f34,f35,f36,f37,f38,f39,f40,f41.trans queue,
    f42.trans mk,entries.copy (fun i l _=>quiet.same _ (by omega)),?_,
    q.toFrame.ready b,v.shelf,q.toFrame.hooks (Reader.zone b.plan) locks,?_,?_,?_,?_⟩
  · intro i small
    rw [quiet.same _ (by omega)]
    exact mask i small
  · refine h.keep b.bank.link ?_
    intro i hi
    unfold PortOwnerView.Fence PortOwnerView.index at hi
    exact q.keep i (by omega) (by omega)
  · exact (q.keep _ (by unfold PortOwnerView.index;omega) (by unfold PortOwnerView.index;omega)).trans door
  · intro i mi
    rw [←deep _ mi,key,key]
    rw [q.prices _ (by unfold ptr PortDeep.base;omega),q.prices _ (by unfold ptr PortDeep.base;omega)]
  · intro i mi
    rw [←sg _ mi,key,key]
    rw [q.prices _ (by unfold ptr PortShadow.base;omega),q.prices _ (by unfold ptr PortShadow.base;omega)]

#print axioms listRun
end PortEpoch.Physical.Door


