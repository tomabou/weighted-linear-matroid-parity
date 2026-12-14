import PortChartRecutWarm
import PortDoorPosted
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

structure ArchiveSlot (u:Input F P) (R:Nat) (y:Ctrl F P)
    (f:Frontline F P) (d:Desk F P) (ds:Nat→Option Nat) (w:Books P) (c:Cutout) (k:Nat)
    (routes:Nat→List Nat) (addr past:Nat→Nat):Prop where
  reg:Registry y (physical u.n) R (vault u.n R) w.cs.length
  home:Home y u.n R (vault u.n R) w addr past
  mirror:Mirror y (physical u.n) (PortRole.bank u.n R) (vault u.n R) ds
  locked:Locked y u.n R (w.folder f.desk c (2*k) (2*k+1)) (extend f.desk w c routes)
  loc:Locator y u.n R
  marked:∀i,i<physical u.n→y.index (freshMask u.n R k+i)=(area f.desk c (2*k) i).toNat

theorem Carved.highFrame (p:Carved t u R x y k) (ar:Arena t u R x)
    (i:Nat) (l:R+296*physical u.n≤i) (h:i<limit u.n R) : y.index i=x.index i :=
  p.fixed _ (by have:=ar.above;omega) (by have:=ar.safe;omega)
    (.inr (by unfold mark;omega))

theorem ArchiveSlot.carry (a:ArchiveSlot u R x f d ds w c k routes addr past)
    (p:Carved t u R x y k) (ar:Arena t u R x)
    (buds:∀i∈(W₁).cs,bud (W₁) i<N₁) :
    ArchiveSlot u R y f d ds w c k routes addr past:=by
  obtain ⟨pos,_,lo,_,_,_,left,right,mid,_,_,high⟩:=place R p.small
  have eq:=p.highFrame ar
  have hn:0<u.n:=by unfold physical at pos;omega
  have h:V₁+16*N₁≤limit u.n R:=by unfold PortSeat.headMasks at mid;omega
  refine ⟨⟨(eq _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans a.reg.base,
    (eq _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans a.reg.endAt⟩,
    PortGauge.Trim.Yard.Files.Repair.Rise.transfer a.home
      (fun i l r=>eq _ (by omega) (by omega)) ?_ (p.qvals ar hn),
    a.mirror.move (fun i l h'=>eq _ (by unfold PortGauge.Trim.Yard.Files.mirror at l;omega) (by omega)),
    a.locked.transfer buds (fun i l r=>eq _ (by unfold handle at l;omega)
      (by unfold handle at r;omega)) (fun i l r=>eq _ (by unfold depot at l;omega) (by omega)),
    a.loc.transport (fun i l r=>eq _ (by unfold PortSeat.table at l;omega)
      (by unfold handle at r;omega)),?_⟩
  · intro j mj i hi
    have q:=Nat.mul_le_mul_left (physical u.n) (a.home.inside j mj)
    rw [Nat.mul_succ] at q
    unfold masks
    apply eq _ (by omega)
    unfold PortSeat.headMasks at mid
    omega
  intro i hi
  exact (eq _ (by unfold PortSeat.headMasks at left;omega) (by omega)).trans (a.marked i hi)

variable (inp:Inputs t u R f d ds w c k x s rr xs w.cs.length V)
include inp

theorem Inputs.leftBound (pre:Shell u f.desk.shelf w) :
    ∀l∈w.cs,(w.link l).1<N₁:=
  fun _ m=>inp.bound _ (List.mem_append_left _ (List.mem_append_right _ (pre.endsOf m).1))

theorem Inputs.free (pre:Shell u f.desk.shelf w) (sl:Slotted u.n w addr):
    ∀l∈w.cs,addr l≠physicalAt u.n k:=by
  apply sl.unused inp.small
  intro l ml
  have e:(w.link l).1∈f.desk.shelf.axes:=List.mem_append_left _
    (List.mem_append_right _ (pre.endsOf ml).1)
  exact ⟨fun h=>inp.fresh.1 (h ▸ e),fun h=>inp.fresh.2.1 (h ▸ e)⟩

theorem Inputs.added :
    Added w (W₁) (Desk.spare w.cs) ∧ (W₁).q (Desk.spare w.cs)=0:=by
  obtain ⟨p,h⟩:=inp.stem
  have neq:Desk.spare w.cs∉w.cs:=fun e=>Nat.lt_irrefl _ (Desk.spareGt e)
  refine ⟨⟨?_,neq,?_⟩,?_⟩
  · simp [Books.folder,h,Books.attach]
  · intro l m
    simp only [Books.folder,h]
    exact Books.atOld neq m
  simp [Books.folder,h,Books.attach,PortChart.Exit.credit]
end PortEpoch.Physical.Recut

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

variable (inp:Inputs t u R f d ds w c k x s rr xs w.cs.length V)
    (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
include inp
theorem Inputs.markSet (i:Nat) : (W₁).sets (Desk.spare w.cs) i=area f.desk c (2*k) i:=by
  obtain ⟨_,h⟩:=inp.stem
  simp [Books.folder,h,Books.attach,PortChart.Exit.widen]

theorem Inputs.markChange (o:Bundle f.desk d f.mark ds b₁ i j c) :
    PortGauge.Trim.Yard.Files.Repair.Rise.Updates (N₁) k ds (T₁):=by
  obtain ⟨_,h⟩:=inp.stem
  intro l _
  simp only [Desk.Response.next,o.before,h,Option.map_some]
  split <;> first|exact .inr (.inr rfl)|split <;>simp

include out
theorem Printed.poster :
    PortRefresh.Plan t u R y (placed rr f.desk d c k) (D₁) ∧
    Live t u s₂ y ∧ Tagged (mark u.n R) (N₁) y (T₁) ∧
    Mirrors t u R y (W₀) (W₁):=by
  obtain ⟨_,_,_,_,_,a⟩:=out.history
  obtain ⟨_,g⟩:=a.issued
  exact ⟨a.plan,g.base.buffer,g.shipment.tags,a.mirrors⟩

theorem Printed.link (post:Shell u (W₀).shelf (W₁)) :
    (W₁).link (Desk.spare w.cs)=orient (placed rr f.desk d c k (2*k)) k:=by
  let l:=(W₁).link (Desk.spare w.cs)
  have m:=post.endsOf (k:=Desk.spare w.cs) (by rw [inp.added.1.slots];exact List.mem_cons_self)
  have p:l.1∈(W₀).shelf.rows ∧ l.2∈(W₀).shelf.cols:=
    ⟨List.mem_append_right _ m.1,List.mem_append_right _ m.2⟩
  unfold l at p
  obtain ⟨b,h⟩:=inp.stem
  have e:(W₁).link (Desk.spare w.cs)=PortChart.Exit.joint f.desk (2*k) (2*k+1) b:=by
    simp [Books.folder,h,Books.attach]
  rw [e] at p ⊢
  have yes:=out.poster inp |>.1.sides.rows (2*k) (Nat.lt_of_succ_lt inp.small)
  by_cases win : b∈f.desk.shelf.rows
  · rw [PortChart.Exit.joint,ite_eq_left win] at p ⊢
    exact (ite_eq_left (yes.mpr p.1)).symm
  rw [PortChart.Exit.joint,ite_eq_right win] at p ⊢
  have neg : ¬(placed rr f.desk d c k (2*k)).rows false=true:=fun m=>
    (List.nodup_append.mp (out.poster inp).1.clear).2.2 _ (yes.mp m) _ p.2 rfl
  exact (ite_eq_right neg).symm

theorem Printed.short (post:Shell u (W₀).shelf (W₁)) :
    w.cs.length<N₁:=by
  let g:=(W₀).shelf
  have l:=(out.poster inp).1
  have sub : g.axes⊆List.range N₁:=fun _ e=>List.mem_range.mpr (l.bound _ e)
  have lim:g.axes.length≤(List.range N₁).length:=ParityDefect.subset_bound l.clear sub
  have d : g.D=(W₁).ds.map Prod.fst:=post.layout.1
  rw [Shelf.axes,List.length_append,Shelf.rows,List.length_append,d,
    List.length_map,Books.ds,List.length_map,inp.added.1.slots,List.length_cons,List.length_range] at lim
  omega

theorem Printed.archive (o:Bundle f.desk d f.mark ds b₁ i j c)
    (wide:128≤header t) (pre:Shell u f.desk.shelf w) (post:Shell u (W₀).shelf (W₁))
    (h:Home x u.n R (V₁) w addr past)
    (m:Mirror x (N₁) (PortRole.bank u.n R) (V₁) ds)
    (lock:Locked x u.n R w routes) (sl:Slotted u.n w addr):
    ArchiveSlot u R y f d ds w c k routes addr past:=by
  obtain ⟨x₁,x₂,f₁,e,v,a⟩:=out.history
  have sm:=inp.small
  have ar:=inp.base.arena
  have buds:∀i∈w.cs,bud w i<N₁:=fun _ l=>inp.bound _ (pre.budAxis l)
  obtain ⟨reg,home,mir,locked,loc⟩:=f₁.warm ar (place R sm).lower inp.reg h m buds lock inp.loc
  obtain ⟨r₁,h₁,m₁⟩:=PortGauge.Trim.Yard.Files.Repair.Rise.shifted (e.shift sm) sm
      reg home mir (inp.free pre sl)
  obtain ⟨r₀,st⟩:=inp.stem
  have locked₁:=o.locks v locked sm inp.fresh st inp.bound pre.layout
  have v₀:=o.dArchive v
  have slot:ArchiveSlot u R x₂ f d ds w c k routes addr past:=
    ⟨r₁,h₁,m₁,locked₁,e.locator sm loc,v₀.masks⟩
  have ar₁:=f₁.protected₀.arena ar
  have ar₂:=(e.protected sm rfl wide).arena ar₁
  exact slot.carry a.frame ar₂ (fun j mj=>a.plan.bound _ (post.budAxis mj))

#print axioms Carved.highFrame
#print axioms ArchiveSlot.carry
#print axioms Inputs.leftBound
#print axioms Inputs.free
#print axioms Inputs.added
#print axioms Inputs.markSet
#print axioms Inputs.markChange
#print axioms Printed.poster
#print axioms Printed.link
#print axioms Printed.short
#print axioms Printed.archive
end PortEpoch.Physical.Recut
