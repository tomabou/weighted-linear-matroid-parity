import PortOwnerWeave

set_option linter.deprecated false
/-! Build the unconditional owner-sweep input using the authenticated cap card, occupied child row and route hooks. No caller-provided owner plan is needed. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

def make (x : Ctrl F P) (n R V M S r g p : Nat) (xs : Legs) (w : Books P) (k : Nat) : Page P :=
  let row:=readAt x (physical n) V w k
  ⟨mark n R,PortRole.bank n R,M,layer V (physical n) (w.link k).1,handle n R,physical n,S,r,g,p,
    xs,w,k,row,fun i j=>x.index (stripe x (row i) M (handle n R) (stem i (row i))+j)⟩

theorem owns (b : Circuit u a a₁ ms₁ job.w job.k job.N job.row owner₀)
    (j : Nat) (_hj : j<job.N) (on : job.live j) :
    job.unit j∈job.ids ∧ job.row (job.unit j)=job.row j:=by
  have m:=b.scope _ on.1 on.2
  have addr:=b.addr _ m on.1
  have ht:=b.contains m on.1
  have r:=b.reps.active _ m
  have loc:=(b.stable _ r _ m (b.reps.owns _ m)).mpr on.1
  have eq : job.unit j=2*owner₀ j:=congrArg (2*·) addr.1.symm
  rw [eq]
  exact ⟨ht,(b.addr _ r loc).2.symm.trans ((congrArg (fun i=>PortOwnerView.code (ms₁ i))
    (b.reps.owns _ m)).trans addr.2)⟩

theorem baseSmall (b : Circuit u a a₁ ms₁ job.w job.k job.N job.row owner₀)
    (hi : i∈job.ids) : job.base i<job.N := by
  obtain ⟨l,_,_,on⟩:=selection.mp hi
  have v:=b.head l on
  unfold base stem
  cases c : headKey (forgetKey job.w job.k) i with
  | none=>
    rw [c] at v
    change job.row i=0 at v
    rw [if_pos v]
    omega
  | some j=>
    rw [c] at v
    change job.row i=1+bud job.w j at v
    have small:=b.small _ (b.before.budAxis (List.mem_of_mem_erase (b.after.topAt c).1))
    split <;>omega

theorem stripeHigh (b : Geometry u a.shelf a₁.shelf w k (physical n) (readAt x (physical n) V w k))
    (hooks : Hooks x n R w routes) (v : V=vault n R) (lo : PortRole.bank n R+physical n≤V)
    (hi : i∈seats (physical n) w k (readAt x (physical n) V w k)) (l : V≤M) :
    PortRole.bank n R+physical n ≤
      stripe x (readAt x (physical n) V w k i) M (handle n R)
        (stem i (readAt x (physical n) V w k i)):=by
  obtain ⟨m,_,_,on⟩:=selection.mp hi
  have t:=b.head m on
  cases c : headKey (forgetKey w k) i with
  | none=>
    rw [c] at t
    change readAt x (physical n) V w k i=0 at t
    rw [stripe,if_pos t]
    omega
  | some j=>
    rw [c] at t
    change readAt x (physical n) V w k i=1+bud w j at t
    have key : j∈w.cs := List.mem_of_mem_erase (b.after.topAt c).1
    have high:=(hooks j key).1
    unfold depot at high
    rw [stripe,if_neg (by omega),stem,if_neg (by omega),show readAt x (physical n) V w k i-1=bud w j by omega]
    omega

structure Basis (x : Ctrl F P) (n R V M S r g p : Nat) (xs : Legs) (w : Books P) (k : Nat) : Prop where
  first : PortRole.bank n R+physical n≤V
  masks : V≤M
  ready : 49≤mark n R
  high : PortRole.bank n R+physical n≤S
  short : r<physical n
  legs : ∀a b,(a,b)∈xs→b<physical n
  len : xs.length≤physical n
  post : Stated x S r g (tip w k) p xs
  marks : ∀j,j<physical n→x.index (M+j)=(w.sets k j).toNat

theorem valid (b : Circuit u a a₁ ms₁ w k (physical n) (readAt x (physical n) V w k) owner₀)
    (e : Basis x n R V M S r g p xs w k) (v : V=vault n R) :
    Valid (make x n R V M S r g p xs w k) :=by
  let job:=make x n R V M S r g p xs w k
  have hi:=e.first
  have rows:=layer.low V (physical n) (w.link k).1
  have head : PortRole.bank n R+physical n≤handle n R:=by unfold handle;omega
  have fill : mark n R+9*physical n≤PortRole.bank n R:=by unfold mark PortRole.bank;omega
  refine ⟨⟨e.ready,fill,Nat.le_trans hi e.masks,Nat.le_trans hi rows,head⟩,
    show physical n%2=0 by unfold physical;omega,e.high,e.short,e.legs,e.len,?_,?_⟩
  · exact fun _ hi=>baseSmall (job:=job) b hi
  exact owns (job:=job) b

theorem supply (b : Circuit u a a₁ ms₁ w k (physical n) (readAt x (physical n) V w k) owner₀)
    (e : Basis x n R V M S r g p xs w k) (v : V=vault n R)
    (hooks : Hooks x n R w routes) (keep : Redirect.Still x y)
    (fixed : Fixed y (mark n R) (PortRole.bank n R) M
       (layer V (physical n) (w.link k).1) (V+13*physical n) (physical n)) :
    InputAt (make x n R V M S r g p xs w k) y:=by
  have a₀:=e.first
  have a₁:=e.high
  have a₂:=e.masks
  have a₃:=e.ready
  have a₄:=layer.low V (physical n) (w.link k).1
  have a₅ : mark n R≤PortRole.bank n R:=by unfold mark PortRole.bank;omega
  have high (l : Nat) (hl : PortRole.bank n R+physical n≤l) : y.index l=x.index l:=
    keep.same l (by unfold Redirect.kept;omega)
  have cycle (l : Nat) (h : 30≤l ∧ l≤35):=keep.same _ (by unfold Redirect.kept;omega : Redirect.kept l)
  have top : handle n R=V+13*physical n:=by rw [handle,v]
  refine ⟨?_,⟨(cycle 30 (by decide)).trans e.post.left,(cycle 31 (by decide)).trans e.post.right,
    (cycle 32 (by decide)).trans e.post.stem,(cycle 33 (by decide)).trans e.post.gate,
    (cycle 34 (by decide)).trans e.post.tip,(cycle 35 (by decide)).trans e.post.mate,
    e.post.source.copy (fun l m _=>high l (by omega))⟩,
    fun j m=>(high (M+j) (by omega)).trans (e.marks _ m),fun j _=>high (layer V (physical n) (w.link k).1+j) (by omega),?_⟩
  · rw [←top] at fixed;exact fixed
  intro i hi
  have z:=stripeHigh b.toGeometry hooks v a₀ hi a₂
  simp only [make,base]
  rw [stripe,high (handle n R+_) (by omega)]
  exact ⟨z,fun _ _=>high _ (by unfold stripe at z;omega)⟩

#print axioms valid
#print axioms supply
end Page

end Arm

end PortOwnerView

/-! Complete setup-to-disclosure execution from the post-Schur arm, cap ticket, roster, physical stack and route stripes. The unit-ticket price counts the direct disclosures, not the inherited descendants. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

variable {f past : Nat→Nat}

def hand (x : Ctrl F P) (n R S r g p : Nat) (xs : Legs) (w : Books P) (k : Nat) (f : Nat→Nat) :=
  make x n R (vault n R) (masks (vault n R) (physical n) (f k)) S r g p xs w k

structure Sources (t : Table) (u : Input F P) (R S r g p : Nat) (xs : Legs)
    (w : Books P) (k : Nat) (f past : Nat→Nat) (x : Ctrl F P)
    (d : Desk F P) (ds : Nat→Option Nat) (routes : Nat→List Nat) : Prop where
  space : PortFreshBank.Space t u x
  arena : Arena t u R x
  size : x.index 1=physical u.n
  dir : Directory (mark u.n R) (physical u.n) x d.s
  tags : Tagged (mark u.n R) (physical u.n) x ds
  ticket : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k
  data : Home x u.n R (vault u.n R) w f past
  reg : x.index (rootCell R (physical u.n))=vault u.n R
  floor : Floor x (physical u.n) R (vault u.n R) w
  hooks : Hooks x u.n R w routes
  post : Stated x S r g (tip w k) p xs
  high : PortRole.bank u.n R+physical u.n≤S
  key : k∈w.cs
  short : r<physical u.n
  tail : p<physical u.n
  legs : ∀a b,(a,b)∈xs→b<physical u.n
  len : xs.length≤physical u.n

def command (t : Table) := Redirect.begin t ;;ₚ press
def bill (n d : Nat) := 1100*physical n+129+(105*physical n+37)*d

variable (e : Sources t u R S r g p xs w k f past x d ds routes)
include e

theorem Sources.room : Redirect.Room (mark u.n R) (PortRole.bank u.n R) (extent t u) (physical u.n) := by
  have b:=e.arena.above
  rw [PortFreshBank.top,PortFreshBank.base] at b
  have low : 49≤extent t u:=by
    have wide:=StencilPivotWindow.ceiling t
    unfold extent positions queueBase PortChart.flags archive
    omega
  unfold mark PortRole.bank
  exact ⟨low,by omega,by omega⟩

theorem Sources.limit : 64≤physical u.n ∧ 49≤mark u.n R ∧
    PortRole.bank u.n R+physical u.n≤vault u.n R ∧ 49≤vault u.n R :=by
  have s:=e.space.legal
  have k : 0<u.n:=by omega
  have b:=(PortGauge.Trim.Yard.Files.space (d:=0) k (Nat.zero_le _) R).upper
  have a : 64≤physical u.n:=by unfold physical;omega
  unfold mark PortRole.bank
  exact ⟨a,by omega,by omega,by omega⟩

theorem Sources.basis : Basis x u.n R (vault u.n R)
    (masks (vault u.n R) (physical u.n) (f k)) S r g p xs w k:=
  ⟨e.limit.2.2.1,by unfold masks;omega,e.limit.2.1,e.high,e.short,e.legs,e.len,e.post,
    (e.data.data _ e.key).bits⟩

theorem Sources.posted : Redirect.Posted x R (vault u.n R) (physical u.n)
    (priceAt (vault u.n R) f k) (masks (vault u.n R) (physical u.n) (f k)) w k :=by
  have a:=e.data.data _ e.key
  exact ⟨e.ticket,e.reg,e.floor.start,a.first,a.second,a.mask,e.post.tip⟩

theorem Sources.go (sc : Scalars P)
    (b : Circuit u a a₁ ms₁ w k (physical u.n) (readAt x (physical u.n) (vault u.n R) w k) owner₀) :
    let task:=hand x u.n R S r g p xs w k f
    ∃y,Runs sc u (command t) x y (bill u.n task.ids.length) ∧
      Reads task x y (extent t u) (bud w k) d ds:=by
  obtain ⟨n,lo,hi,m⟩:=e.limit
  have val:=valid b e.basis rfl
  have short:=b.small _ (b.before.budAxis e.key)
  have high:=b.small _ (show (w.link k).1∈a.shelf.axes from by
    have member:=(b.before.endsOf e.key).1
    exact List.mem_append_left _ (List.mem_append_right _ member))
  have win : 49≤priceAt (vault u.n R) f k:=by unfold priceAt PortGauge.Trim.Yard.Files.slots;omega
  obtain ⟨z,go,alive,fixed,addr⟩:=Redirect.beginRun sc e.space e.arena e.size e.posted e.floor.toBase n win m high short
    (by rw [e.post.mate];exact e.tail)
  rw [e.post.mate] at addr
  have atZ:=supply b e.basis rfl e.hooks alive fixed
  have dir:=e.dir.copy (y:=z) (fun i l _=>alive.same _ (by unfold Redirect.kept;omega))
  have tags : Tagged (mark u.n R) (physical u.n) z ds:=by
    intro i hi
    rw [alive.same _ (by unfold Redirect.kept bank;omega),e.tags _ hi]
  let task:=hand x u.n R S r g p xs w k f
  have given : Enter task z (bud w k) (extent t u) d:=⟨atZ,addr,short,e.room,dir⟩
  obtain ⟨y,r,done⟩:=pressRun sc u val given
  refine ⟨y,(go.seq r).mono ?_,(done.read val given tags).join val alive e.room.low e.dir⟩
  change 1041*physical u.n+109+(59*physical u.n+20+(105*physical u.n+37)*task.ids.length)≤bill u.n task.ids.length
  unfold bill;omega

#print axioms Sources.go
end Page

end Arm

end PortOwnerView

/-! Prove the active raw directory and sparse tags coincide with the released semantic desk. An old alias is recycled only when its previous owner was consumed. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

open Redirect (lit)
variable {ds₀ : Nat→Option Nat} {raw : Nat→Nat}

structure Exterior (job : Page P) (a a₁ d : Desk F P) (ms ms₁ : Nat→Option Nat)
    (raw : Nat→Nat) (D : Nat) : Prop where
  stays : ∀i∈a.shelf.axes,d.s.g.block i≠d.s.g.block D→i∈a₁.shelf.axes
  zone : ∀i∈a₁.shelf.axes, job.live i ↔ d.s.g.block i=d.s.g.block D
  info : ∀i∈a₁.shelf.axes, ¬job.live i →
    raw i=d.s.g.block i ∧
    ms₁ (a₁.s.g.block i)=ms (a.s.g.block i) ∧
    a₁.s.g.role i=a.s.g.role i ∧
    a₁.s.prev (a₁.s.g.block i)=(a.s.prev (a.s.g.block i)).map (Book.reroute D job.tail) ∧
    a₁.s.gate (a₁.s.g.block i)=a.s.gate (a.s.g.block i)

structure Named (job : Page P) (a a₁ d : Desk F P) (ms ds ms₁ ds₁ : Nat→Option Nat)
    (raw : Nat→Nat) (u : Input F P) (D : Nat) : Prop where
  old : AwakeView a d ms ds
  now : View a₁ (encode a₁ raw) ms₁ ds₁
  record : Exterior job a a₁ d ms ms₁ raw D
  rule : Circuit u a a₁ ms₁ job.w job.k job.N job.row raw

variable (e : Named job a a₁ d ms ds ms₁ ds₁ raw u D)
include e

theorem Named.rawAt (m : i∈a₁.shelf.axes) : job.labels d i=raw i:=by
  unfold labels aliasAt
  split
  next l=>exact (e.rule.addr _ m l.1).1.symm
  next off=>exact (e.record.info _ m off).1.symm

theorem Named.fresh (live : i∈a₁.shelf.axes) (on : job.live i):
    2*raw i∈job.ids ∧ job.row (2*raw i)=job.row i :=by
  have m:=e.rule.reps.active _ live
  have k:=e.rule.reps.owns _ live
  have c:=(e.rule.stable _ m _ live k).mpr on.1
  exact ⟨e.rule.contains live on.1,(e.rule.addr _ m c).2.symm.trans
    ((congrArg (fun j=>PortOwnerView.code (ms₁ j)) k).trans (e.rule.addr _ live on.1).2)⟩

theorem Named.oldSeat (live : i∈a₁.shelf.axes) (off : ¬job.live i) :
    2*raw i∉job.ids :=by
  intro hit
  have c:=(selection.mp hit).2.2.2
  have m:=e.rule.reps.active _ live
  have yes:=(e.rule.stable _ m _ live (e.rule.reps.owns _ live)).mp c
  exact off ⟨yes,fun eq=>e.rule.gone (show job.tip₀∈a₁.shelf.axes from eq ▸ live)⟩

theorem Named.tagAt (none : 2*i∉job.ids) :
    ds₁ i=if i=d.s.g.block D then Option.none else ds i :=by
  have fresh (j : Nat) (on : ds₁ i=some j) :
      i≠d.s.g.block D ∧ ds₁ i=ds i:=by
    obtain ⟨m,hj⟩:=e.now.anchors i j on
    change raw j=i at hj
    have no : ¬job.live j:=fun l=>none (hj ▸ (e.fresh m l).1)
    obtain ⟨val,tag,_⟩:=e.record.info _ m no
    have k:=val.symm.trans hj
    have outside:=mt (e.record.zone _ m).mpr no
    have next : ds₁ (raw j)=ms₁ (a₁.s.g.block j):=e.now.tags _ m
    rw [hj] at next
    refine ⟨fun t=>outside (k.trans t),next.trans (tag.trans ?_)⟩
    rw [←k,e.old.tags _ (e.rule.subset m)]
  by_cases hit : ∃j,ds₁ i=some j
  · obtain ⟨j,u⟩:=hit
    obtain ⟨o,val⟩:=fresh j u
    rw [if_neg o,val]
  have zero : ds₁ i=Option.none:=by
    cases h:ds₁ i with
    | none=>rfl
    | some j=>exact False.elim (hit ⟨j,h⟩)
  by_cases used : i=d.s.g.block D
  · rw [if_pos used,zero]
  rw [if_neg used]
  cases h : ds i with
  | none=>exact zero
  | some j=>
    obtain ⟨m,v⟩:=e.old.anchors i j h
    have off : d.s.g.block j≠d.s.g.block D:=fun t=>used (v.symm.trans t)
    have live:=e.record.stays _ m off
    obtain ⟨val,tag,_⟩:=e.record.info _ live (mt (e.record.zone _ live).mp off)
    have eq:=val.trans v
    have next : ds₁ (raw j)=ms₁ (a₁.s.g.block j):=e.now.tags _ live
    rw [eq,tag,←e.old.tags _ m,v,h] at next
    exact next

theorem Named.decode (i : Nat) :
    job.emitTag ds (d.s.g.block D) i=PortRoster.Stem.encode (ds₁ i):=by
  rw [codeEq,emitTag]
  split
  next mem=>
    have m:=e.rule.axis mem
    have stable:=e.rule.own mem
    have n : raw (2*i)=i:=by omega
    have hit:=e.rule.addr _ m (selection.mp mem).2.2.2
    have exact₀ : ds₁ (raw (2*i))=ms₁ (a₁.s.g.block (2*i)):=e.now.tags _ m
    rw [n] at exact₀
    rw [exact₀,hit.2]
  next absent=>
    rw [e.tagAt absent]
    split <;>rfl

#print axioms Named.rawAt
#print axioms Named.decode
end Page

end Arm

end PortOwnerView

/-! A disclosed donor never inherits a stale parent. Dormant slots are opaque; phase readers see only headers of live senders. Repeated active names trigger one idempotent redirect. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

open Redirect (lit)
variable {ds₀ : Nat→Option Nat} {raw : Nat→Nat}

structure Illuminated (a : Page P) (x : Ctrl F P) (A : Nat) (z : Desk F P) : Prop where
  dark : ∀ i∈z.shelf.axes, x.index (A+i)≠0
  inside : ∀ i∈z.shelf.axes,a.live i→
    a.ink i=PortClockShift.code (z.s.g.role i) ∧ Header z i (a.result i)
  outside : ∀ i∈z.shelf.axes,¬a.live i→x.index (a.U+i)=PortClockShift.code (z.s.g.role i)

variable (e : Named job a a₁ d ms ds ms₁ ds₁ raw u D)
include e

theorem Named.internal (p : Valid job)
    (v : Illuminated job x A a₁) (m : i∈a₁.shelf.axes) (live : job.live i)
    (on : a₁.s.g.role i=.plus):
    job.links x A D d (raw i)=a₁.s.prev (a₁.s.g.block i) ∧
    job.doors d (raw i)=a₁.s.gate (a₁.s.g.block i) :=by
  have n:=e.rule.small _ (e.rule.subset m)
  have valid:=e.fresh m live
  have same : job.base (2*raw i)=job.base i :=by
    have eq : job.unit i=2*raw i:=congrArg (2*·) (e.rule.addr _ m live.1).1.symm
    rw [←eq,baseEq p n live]
  have vis:=(v.inside _ m live).2
  rw [links,doors,previous,gateway,if_pos valid.1,if_pos valid.1,
    result,same]
  unfold result at vis
  cases q : probe (job.base i) job.r job.xs with
  | none =>
    rw [q] at vis
    exact False.elim (vis on)
  | some p₀ =>
    obtain ⟨p,g⟩:=p₀
    rw [q] at vis
    exact ⟨vis.1.symm,vis.2.symm⟩

theorem Named.external (v : Illuminated job x A a₁)
    (z₀ : Directory job.T job.N x d.s) (m : i∈a₁.shelf.axes) (off : ¬job.live i)
    (on : a₁.s.g.role i=.plus):
    job.links x A D d (raw i)=a₁.s.prev (a₁.s.g.block i) ∧
    job.doors d (raw i)=a₁.s.gate (a₁.s.g.block i) :=by
  obtain ⟨eq,_,role,prev,gate⟩:=e.record.info _ m off
  have old:=role.symm.trans on
  have live:=e.rule.subset m
  have seen : lit x (A+i) (job.U+i):=by
    refine ⟨v.dark _ m,(v.outside _ m off).trans ?_⟩
    rw [on]
    rfl
  have cold:=e.oldSeat m off
  rw [links,doors,previous,gateway,if_neg cold,if_neg cold,eq,prev,gate,
    Redirect.routedAt z₀.slots _ (e.rule.small _ live) seen,e.old.prev _ live old,e.old.gate _ live old]
  exact ⟨rfl,rfl⟩

theorem Named.written (p : Valid job) (v : Illuminated job x A a₁)
    (z₀ : Directory job.T job.N x d.s) :
    AwakeView a₁ (job.output x A D d a₁) ms₁ ds₁:=by
  unfold output
  refine e.now.written (fun i m=>e.rawAt m) ?_
  intro i m h
  change job.links x A D d (job.labels d i)=_ ∧ job.doors d (job.labels d i)=_
  rw [e.rawAt m]
  by_cases live:job.live i
  · exact e.internal p v m live h
  exact e.external v z₀ m live h

theorem Named.finish (p : Valid job) (v : Illuminated job x A a₁)
    (z₀ : Directory job.T job.N x d.s) (receipt : Reads job x y A D d ds) :
    let d₁:=job.output x A D d a₁
    AwakeView a₁ d₁ ms₁ ds₁ ∧ Directory job.T job.N y d₁.s ∧ Tagged job.T job.N y ds₁ ∧
      ∀i∈d₁.shelf.axes,y.index (job.U+i)=PortClockShift.code (d₁.s.g.role i) :=by
  refine ⟨e.written p v z₀,receipt.dir _,fun i h=>(receipt.tag _ h).trans (e.decode _),?_⟩
  intro i mi
  change i∈a₁.shelf.axes at mi
  change y.index (job.U+i)=PortClockShift.code (a₁.s.g.role i)
  rw [receipt.hue _ (e.rule.small _ (e.rule.subset mi))]
  split
  next on=>exact (v.inside _ mi on).1
  next off=>exact v.outside _ mi off

#print axioms Named.written
#print axioms Named.finish
end Page

end Arm

end PortOwnerView

/-! Derive the alias transition law directly from the charged rehead and its predecessor path. The erased old mark can never be confused with a surviving representative. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}

variable (h : Station sc u s w) (mk : k∈w.cs)
  (pay : w.falling s.desk s.mark k=true)
  (same : (z.tick δ).desk=s.desk)
  (cal : Calibration z h.board k r b mk sc δ)

local notation "Z" => (z.openArm h.board k mk δ q pool r p xs)
local notation "Y" => (Desk.dim (Log.desk (Z)) (dictionary s w k q pool))
local notation "D" => (RebuildMove.bud h.board.w k)
local notation "B" => (s.desk.s.g.block D)
local notation "T" => (remarks z D s.mark q pool (occupied w k q.key))
local notation "A" => (Frontline.mk (Y) (T) (dictionary s w k q pool))
local notation "W" => (forgetKey w k)
local notation "ρ" => (splice s.desk d.s.g.block (picked (Y) (T)) (B))


namespace Arm
open BoardCalendar (Thread Inside Driven)
open PortChart.Exit.Station (splitKey splitPool Backed)
open ParityGuard (Role)
open PortSeat (Hooks)
variable {graph₀ : ParityBR.Graph Nat} {arrival : Nat} {row : Nat→Nat} {routes : Nat→List Nat}
variable (lay : Inside q graph₀ h.board k b)
  (arm : Thread (z.before h.board δ) h.board k b r mk sc δ q pool arrival p xs)
  (key : q.key=splitKey u w k) (pack : pool=splitPool u w k routes)


open PortChart hiding physical
open PortGauge.Trim.Yard (vault)
open PortSeat (handle)
open Page (Sources)
variable {S γ : Nat} {f past : Nat→Nat}
local notation "Task" => (Page.hand x u.n R S r γ p xs w k f)
local notation "Row" => (readAt x (physical u.n) (vault u.n R) w k)
local notation "Num" => (names (Y) (ρ) (T))

variable (e : AwakeView s.desk d s.mark ds)

include h mk pay same cal lay arm e
theorem continuity (cert : Circuit u s.desk (Y) (T) w k (physical u.n) (Row) (ρ)) :
    Page.Exterior (Task) s.desk (Y) d s.mark (T) (ρ) (bud w k):=by
  have c:=released (q:=q) (pool:=pool) (xs:=xs) (p:=p) h mk same cal
  have killed : bud w k∈s.desk.shelf.axes:=cert.before.budAxis mk
  have id (i : Nat) (m:i∈s.desk.shelf.axes) :
      d.s.g.block i=d.s.g.block (bud w k) ↔ s.desk.s.g.block i=(B) :=
    e.same m killed
  have hit (i : Nat) (m:i∈(Y).shelf.axes) :
      (Task).live i ↔ s.desk.s.g.block i=(B):=by
    have b₀:=h.slotAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay cal m
    exact ⟨fun q=>b₀.mp q.1,fun q=>⟨b₀.mpr q,fun eq=>cert.gone (show (Task).tip₀∈(Y).shelf.axes from eq ▸ m)⟩⟩
  refine ⟨fun i mi off=>c.remains _ mi (mt (id _ mi).mpr off),
    fun i mi=>(hit _ mi).trans (id i (c.subset mi)).symm,?_⟩
  intro i m off
  have blocked:=mt (hit _ m).mpr off
  have prior:=c.subset m
  obtain ⟨_,_,_,_,gate,prev,tag⟩:=h.preserved mk same cal lay arm prior blocked
  have outer:=h.oldRole mk pay same cal lay arm prior blocked
  have slot₀:=c.stable i m blocked
  refine ⟨if_neg blocked,?_,outer,?_,?_⟩
  · rw [slot₀];exact tag
  · rw [slot₀];exact prev
  rw [slot₀];exact gate

omit h mk pay same cal lay arm e in
theorem stance_zero (i d₀ f g : Nat) (a : Option (Nat×Nat)) :
    stance i d₀ 0 f a=stance i d₀ 0 g a:=by
  cases a <;>simp [stance,eligible]

include key pack
theorem light (cert : Circuit u s.desk (Y) (T) w k (physical u.n) (Row) (ρ)) (hist : Backed sc u s w routes) (cache : Hooks x u.n R w routes)
    (dark : ∀i∈(Y).shelf.axes,x.index (extent t u+i)≠0)
    (roles : PortRole.Words u.n R x d):
    Page.Illuminated (Task) x (extent t u) (Y):=by
  have trans:=continuity (S:=S) (γ:=γ) (f:=f) h mk pay same cal lay arm e cert
  have active (i : Nat) (m : i∈(Y).shelf.axes) := cert.small _ (cert.subset m)
  refine ⟨dark,?_,?_⟩
  · intro i m l
    have proof:=identifies h mk pay same cal lay arm key pack cert.toGeometry hist cache m l.1
    dsimp only at proof
    refine ⟨?_,proof.2⟩
    have o:=Page.owns (job:=(Task)) cert i (active i m) l
    have rowEq : (Row) ((Task).unit i)=(Row) i:=o.2
    have baseEq : (Task).base ((Task).unit i)=(Task).base i:=by
      change stem _ ((Row) _) = stem i ((Row) i)
      rw [rowEq]
      change stem (2*unpack i ((Row) i)) _=_
      unfold stem unpack
      split <;>omega
    change PortClockShift.code (stance i (stem i ((Row) i)) ((Row) i)
      (x.index (stripe x ((Row) ((Task).unit i)) (Task).M (handle u.n R) ((Task).base ((Task).unit i))+i))
      (probe (stem i ((Row) i)) r xs))=_
    rw [proof.1,rowEq,baseEq]
    by_cases z:(Row) i=0
    · rw [z,stance_zero i _ _ (bits x u.n R (stem i 0) i)]
    rw [stripe,if_neg z]
    rfl
  intro i m off
  have old:=roles i (by rw [e.shelf];exact cert.subset m)
  rw [e.roles] at old
  exact old.trans (congrArg PortClockShift.code (trans.info i m off).2.2.1.symm)

#print axioms continuity
#print axioms light

end Arm

end PortOwnerView

/-! Kernel composition at a true rehead: every live resulting predecessor lies on the released shelf. In particular no sender points to the freed bud or tip, even if the old owner is reused. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}

variable (h : Station sc u s w) (mk : k∈w.cs)
  (pay : w.falling s.desk s.mark k=true)
  (same : (z.tick δ).desk=s.desk)
  (cal : Calibration z h.board k r b mk sc δ)

local notation "Z" => (z.openArm h.board k mk δ q pool r p xs)
local notation "Y" => (Desk.dim (Log.desk (Z)) (dictionary s w k q pool))
local notation "D" => (RebuildMove.bud h.board.w k)
local notation "B" => (s.desk.s.g.block D)
local notation "T" => (remarks z D s.mark q pool (occupied w k q.key))
local notation "A" => (Frontline.mk (Y) (T) (dictionary s w k q pool))
local notation "W" => (forgetKey w k)
local notation "ρ" => (splice s.desk d.s.g.block (picked (Y) (T)) (B))


namespace Arm
open BoardCalendar (Thread Inside Driven)
open PortChart.Exit.Station (splitKey splitPool Backed)
open ParityGuard (Role)
open PortSeat (Hooks)
variable {graph₀ : ParityBR.Graph Nat} {arrival : Nat} {row : Nat→Nat} {routes : Nat→List Nat}
variable (lay : Inside q graph₀ h.board k b)
  (arm : Thread (z.before h.board δ) h.board k b r mk sc δ q pool arrival p xs)
  (key : q.key=splitKey u w k) (pack : pool=splitPool u w k routes)


open PortChart hiding physical
open PortGauge.Trim.Yard (vault)
open PortSeat (handle)
open Page (Sources)
variable {S γ : Nat} {f past : Nat→Nat}
local notation "Task" => (Page.hand x u.n R S r γ p xs w k f)
local notation "Row" => (readAt x (physical u.n) (vault u.n R) w k)
local notation "Num" => (names (Y) (ρ) (T))

variable {rr : PortRoster.Roster}

theorem rosterPresent (encoded : PortRoster.Encoded t u rr x)
    (sides : PortRoster.Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (mi : i∈a.shelf.axes) (small : i<physical u.n) :
    x.index (extent t u+i)≠0:=by
  rw [encoded i small]
  rcases List.mem_append.mp mi with c|c
  · have h:=(sides.rows _ small).mpr c
    cases e:rr i <;>rw [e] at h <;> first|contradiction|decide
  have h:=(sides.cols _ small).mpr c
  cases e:rr i <;>rw [e] at h <;> first|contradiction|decide

include h mk same
theorem feesSame :
    (Y).s.g.h=s.desk.s.g.h:=by
  have ht:=Thread.table (s:=z) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)
  have now:=congrArg (fun a : Desk F P=>a.s.g.h) same
  exact ht.2.2.1.trans now

include cal
omit same in
theorem noGhost (app : Turnstile sc u (A) (W)) (e : AwakeView (Y) d₁ (T) ds₁)
    (plus : d₁.s.g.role i=.plus) (points : d₁.s.prev (d₁.s.g.block i)=some j) :
    j∈d₁.shelf.axes ∧ j≠bud w k ∧ j≠tip w k:=by
  rw [e.roles] at plus
  have mi:=app.corner.live plus
  rw [e.prev _ mi plus] at points
  have mj:=app.corner.live (app.corner.book.parent i j plus points).1
  have old:=(h.hereAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk cal).mp mj
  rw [e.shelf]
  exact ⟨mj,fun eq=>old.2 (eq.symm ▸ RebuildMove.budSlot h.board.w k),
    fun eq=>old.2 (eq.symm ▸ RebuildMove.tipSlot h.board.w k)⟩

include pay lay arm key pack
theorem issued (e : AwakeView s.desk d s.mark ds)
    (app : Turnstile sc u (A) (W)) (top : Topology w)
    (even : u.m%2=0) (paired : Paired w)
    (bound : ∀i∈s.desk.shelf.axes,i<physical u.n) (hist : Backed sc u s w routes)
    (sources : Sources t u R S r γ p xs w k f past x d ds routes)
    (encoded : PortRoster.Encoded t u rr x)
    (sides : PortRoster.Shows (physical u.n) rr false (Y).shelf.rows (Y).shelf.cols)
    (roles : PortRole.Words u.n R x d) :
    ∃y d₁ ds₁,Runs sc u (Page.command t) x y (Page.bill u.n (Task).ids.length) ∧
      Page.Finishes (Task) x y ∧ AwakeView (Y) d₁ (T) ds₁ ∧
      PortArm.Directory (PortScanArena.mark u.n R) (physical u.n) y d₁.s ∧
      PortArm.Donor.Tagged (PortScanArena.mark u.n R) (physical u.n) y ds₁ ∧
      PortRole.Words u.n R y d₁ ∧
      ∀i j,d₁.s.g.role i=.plus → d₁.s.prev (d₁.s.g.block i)=some j →
         j∈d₁.shelf.axes ∧ j≠bud w k ∧ j≠tip w k:=by
  have cc:=circuit h mk pay same cal e app top even paired bound sources.floor
  have prev:=continuity (S:=S) (γ:=γ) (f:=f) h mk pay same cal lay arm e cc
  have named : Page.Named (Task) s.desk (Y) d s.mark ds (T) (Num) (ρ) u (bud w k):=
    ⟨e,rebind (d:=ghost s.desk d) h mk same cal e.ghost even paired app,prev,cc⟩
  have high (i : Nat) (m:i∈(Y).shelf.axes) := rosterPresent (a:=(Y)) encoded sides m
    (bound _ (cc.subset m))
  have dark:=light (S:=S) (γ:=γ) (f:=f) h mk pay same cal lay arm key pack e cc hist sources.hooks high roles
  have valid:=Page.valid cc sources.basis rfl
  obtain ⟨y,go,g⟩:=sources.go sc cc
  obtain ⟨v₀,dir,tags,hue⟩:=named.finish valid dark sources.dir g
  exact ⟨y,_,_,go,g.toFinishes,v₀,dir,tags,hue,fun _ _ on pt=>noGhost h mk cal app v₀ on pt⟩

#print axioms feesSame
#print axioms noGhost
#print axioms issued

end Arm

end PortOwnerView

/-! Release leaves the real matrix, roster, charged cap file, immutable hook stripes, fuel stock, prices and six arm argument registers in place. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

open StencilPort (header)
open PortFreshBank (Space Stored)
open PortRoster (Encoded Shows)
open PortClip (Live)
variable {rr : PortRoster.Roster} {st : FiveStore.Store F} {stock : List Nat} {f past : Nat→Nat}
  {v₀ : Ctrl F P}

structure Frame (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀j,Redirect.kept j→j<mark n R ∨ PortRole.bank n R+physical n≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Finishes.frame (e : Finishes (hand x n R S r g p xs w k f) x y) :
    Frame n R x y:=by
  refine ⟨fun j m o=>e.keep _ ?_,e.field,e.val,e.res⟩
  simp only [reserved,hand,make]
  unfold mark PortRole.bank at *
  exact ⟨m,by omega,by omega,by omega⟩

theorem Frame.full (e : Frame n R x y) (pos:0<n) (i : Nat) (hi:vault n R≤i) :
    y.index i=x.index i:=by
  have wide : 64≤physical n:=by unfold physical;omega
  have lim:=(PortGauge.Trim.Yard.Files.space (d:=0) pos (Nat.zero_le _) R).upper
  exact e.keep i (by unfold Redirect.kept;omega) (.inr (by unfold PortRole.bank;omega))

theorem Frame.arm (e : Frame n R x y) (hi:PortRole.bank n R+physical n≤S)
    (h : Stated x S r g j p xs) (wide : 64≤physical n) :
    Stated y S r g j p xs:=by
  have low:49≤mark n R:=by unfold mark;omega
  have keep (a : Nat) (h : 30≤a ∧ a≤35) : y.index a=x.index a:=
    e.keep _ (by unfold Redirect.kept;omega) (.inl (by omega))
  refine ⟨(keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,
    (keep _ (by decide)).trans h.stem,(keep _ (by decide)).trans h.gate,
    (keep _ (by decide)).trans h.tip,(keep _ (by decide)).trans h.mate,
    h.source.copy (fun i l _=>e.keep _ ?_ (.inr (by omega)))⟩
  unfold PortRole.bank at hi
  unfold Redirect.kept
  omega

variable (c : Frame u.n R x y) (ar : Arena t u R x)
include c ar

theorem Frame.low (i : Nat) (l : i<10 ∨ 49≤i) (bound : i≤PortFreshBank.top t u+1) :
    y.index i=x.index i:=by
  have a:=ar.above
  exact c.keep _ (by unfold Redirect.kept;omega) (.inl (by unfold mark;omega))

theorem Frame.dim : y.index 1=x.index 1:=c.low ar _ (by decide) (by omega)
theorem Frame.arena : Arena t u R y:=by
  have h:=PortFreshBank.before t u
  have l:=PortScanArena.below t u
  have k:=ar.above
  have f : 49≤PortFreshBank.top t u:=by omega
  refine ⟨k,?_,(c.low ar _ (by omega) (by omega)).trans ar.first,
    (c.low ar _ (by omega) (by omega)).trans ar.last⟩
  rw [c.low ar _ (by omega) (by omega)]
  exact ar.safe

theorem Frame.space (sp : Space t u x) : Space t u y:=by
  have a:=PortFreshBank.before t u
  have b : PortFreshBank.base t u≤PortFreshBank.top t u:=by unfold PortFreshBank.top;omega
  refine ⟨⟨(c.low ar _ (by omega) (by omega)).trans sp.dim,
     (c.low ar _ (by omega) (by omega)).trans sp.pairs,sp.small,?_⟩,
    (c.low ar _ (by omega) (by omega)).trans sp.rank,?_,sp.even,sp.legal⟩
  · rw [c.low ar _ (by omega) (by omega)]
    exact sp.room
  rw [c.low ar _ (by omega) (by omega)]
  exact sp.high

theorem Frame.encoded (g : Encoded t u rr x) : Encoded t u rr y:=by
  have lo:=StencilPivotWindow.ceiling t
  have low : 49≤extent t u:=by unfold extent positions queueBase PortChart.flags archive;omega
  intro i hi
  rw [c.low ar _ (by omega) (by unfold PortFreshBank.top PortFreshBank.base physical;omega)]
  exact g i hi

theorem Frame.stored (g : Stored t u x stock) : Stored t u y stock:=by
  have h:=PortFreshBank.before t u
  exact g.keep (fun i a b=>c.low ar _ (by omega) (by omega))

theorem Frame.live (v : Live t u st x) : Live t u st y:=by
  have b:=PortScanArena.below t u
  have c₀:=PortFreshBank.before t u
  have a:=ar.above
  have h:=ar.safe
  have k:=PortScanArena.location u.n R
  have hi : PortRole.bank u.n R+physical u.n≤x.index (header t+1):=by
    unfold PortRole.bank
    unfold PortScanArena.dynamic at k
    omega
  refine StencilPivotWindow.keep v ?_ (fun i _=>congrFun c.field i)
  intro i n
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortScanArena.key t u.n ∨ x.index (header t+1)≤i at n
  by_cases p:x.index (header t+1)≤i
  · exact c.keep i (by unfold Redirect.kept;omega) (.inr (by omega))
  exact c.low ar i (by omega) (by omega)

#print axioms Frame.live
#print axioms Frame.stored
#print axioms Frame.space
#print axioms Frame.encoded
end Page

end Arm

end PortOwnerView

