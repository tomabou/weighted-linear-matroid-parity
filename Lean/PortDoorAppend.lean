import PortDoorArchive
import PortChartGaugeFileRoutes
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortGrowth (Trail fixed place)
open PortSeat (Locator)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortChart.Exit (Books area)
open PortChart.Exit.Reopen.Gauge.Stack (extend birth)
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files (Home)
open PortGauge.Trim.Yard.Files.Repair (Ready Safe Mirror)
open PortGauge.Trim.Yard.Files.Repair.Rise (nextSlot history Slotted)
open PortOwnerView (Cached)
variable {w:Books P} {routes:Nat→List Nat} {f:Frontline F P} {addr past:Nat→Nat}
  {V:PortPrefix.Book F P}
local notation "W₁" => w.folder f.desk c (2*k) (2*k+1)
local notation "D₁" => aliasAfter f.desk d c k
local notation "T₁" => Response.fuse.next d c (2*k+1) ds
local notation "V₁" => vault u.n R
local notation "N₁" => physical u.n

open PortChart.Exit.Reopen (Shell bud)
open PortGauge.Trim.Yard.Files (masks rootCell)
open PortGauge.Trim.Yard.Files.Repair.Rise (Added fresh physicalAt orient)
open PortSeat (freshMask handle depot)
open PortEpoch.Physical.Recut
local notation "W₀" => f.desk.clip c (2*k) (2*k+1)
variable {b₁:Units f.desk.s.g Nat} {n:Nat}

theorem Printed.appendRun
    (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
    (o:Bundle f.desk d f.mark ds b₁ i j c) (sc:Scalars P)
    (inp:Inputs t u R f d ds w c k x s rr xs w.cs.length V)
    (wide:128≤header t) (pre:Shell u f.desk.shelf w) (post:Shell u (W₀).shelf (W₁))
    (h:Home x u.n R (V₁) w addr past)
    (m:Mirror x (N₁) (PortRole.bank u.n R) (V₁) ds)
    (lock:Locked x u.n R w routes) (sl:Slotted u.n w addr)
    (cache:Cached x (N₁) R (V₁) w) (stow:x.index (R+55*N₁)=2*k):
    ∃z,Runs sc u (append t) y z (5329*physical u.n) ∧ Appended t u R y z s₂ rr f d ds w c k routes addr past:=by
  have slot:=out.archive inp o wide pre post h m lock sl
  have link:=out.link inp post
  obtain ⟨plan,live,tags,mirrors⟩:=out.poster inp
  obtain ⟨v,rx,safe,ready⟩:=PortGauge.Trim.Yard.Files.Repair.Rise.appendRun sc plan live tags
    slot.reg slot.home slot.mirror slot.loc inp.small ((out.stash inp.base.arena).trans stow)
    link (out.short inp post) inp.added.2 (fun i l=>by unfold fresh;rw [slot.marked i l,inp.markSet i])
    inp.added.1 (inp.free pre sl) (inp.leftBound pre) (inp.markChange o)
  have sp:=ready.bank.space
  have n:=sp.nonzero
  have hi:=sp.upper
  have many:=Nat.mul_le_mul_left (N₁) n
  have cv:Cached v (N₁) R (V₁) w:=by
    apply cache.keep (by omega) (inp.leftBound pre)
    intro i a
    refine (safe.keep _ ?_).trans (out.owner inp.base.arena _ a)
    unfold PortOwnerView.Fence PortOwnerView.index at a
    unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell PortGauge.Trim.Yard.Files.tail
    omega
  have ctx:PortOwnerView.Cons w (W₁) (Desk.spare w.cs):=
    ⟨inp.added.1.slots,fun i mi=>⟨(inp.added.1.old i mi).1,(inp.added.1.old i mi).2.1⟩⟩
  obtain ⟨z,ry,g⟩:=PortOwnerView.Machine.adjoinRun sc ready cv pre post ctx
  have buds:∀i∈(W₁).cs,bud (W₁) i<N₁:=fun _ l=>plan.bound _ (post.budAxis l)
  have vk:=safe.locked sp slot.locked buds
  have vl:=safe.locator sp slot.loc
  have old:∀i,i<V₁ ∨ V₁+8*N₁≤i→z.value i=y.value i:=
    fun i m=>(congrFun g.val i).trans (safe.val i m)
  refine ⟨z,(rx.seq ry).mono (by omega),g.ready,g.cached,?_,?_,vk.transfer buds ?_ ?_,
    vl.transport ?_,sl.next inp.added.1 ?_,?_,?_,old,g.field.trans safe.field,g.res.trans safe.res⟩
  · intro i mi
    have e:=safe.signed sp mirrors.signed plan.bound i mi
    unfold PortDeadlineMerge.key at e ⊢
    rw [g.val]
    exact e
  · intro i mi
    have e:=mirrors.deep i mi
    unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortDeep.base at e ⊢
    rw [old _ (by omega),old _ (by omega)]
    exact e
  · intro i l a
    unfold handle at l a
    exact g.bank sp _ (by omega) (by omega)
  · intro i l a
    unfold depot at l a
    exact g.bank sp _ (by omega) (by omega)
  · intro i l a
    unfold PortSeat.table at l
    unfold handle at a
    exact g.bank sp _ (by omega) (by omega)
  · unfold fresh
    rw [link,orient]
    split <;> simp
  · intro i l h
    exact (g.low sp i (by omega) (by unfold PortOwnerView.index;omega)).trans (safe.low sp i (by omega) h)
  · intro i l h
    refine Eq.trans ?_ (safe.high sp i l)
    rcases h with a | a
    · exact g.bank sp i (by omega) a
    · exact g.high sp i a

#print axioms Printed.appendRun
end PortEpoch.Physical.Recut
