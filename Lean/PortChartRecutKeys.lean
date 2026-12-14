import PortChartRecutFork
import PortArmRoster
import BoardChronicleReshape

/-! The displayed owner names only need agree with the logical names
up to equality, and only on active axes. The leader for both readings
is the image of one old arm endpoint. -/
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

open ForestLine.Executable.Desk (Response)
open PortOwnerView (reshape)
open PortChart.Exit.Sweeper.Evict (roster arity)

def sources (c:Cutout) :=
  let w:=c.xs++c.ys.reverse
  if c.i=c.j then w else c.i::w

def observed (d:Desk F P) (ds:Nat→Option Nat) (c:Cutout) (N:Nat) :=
  roster ds (c.keys d.s.g.block) N

def chord (a:Desk F P) (c:Cutout) (i:Nat) : Prop :=
  a.s.activeKey c (a.s.g.block i)

instance : Decidable (chord a c i) := by unfold chord;infer_instance

theorem keyMap (f:Nat→Nat) (c:Cutout) : c.keys f=(sources c).map f := by
  by_cases e:c.i=c.j <;> simp [Cutout.keys,sources,e]

theorem span (a d:Desk F P) (c:Cutout) :
    (c.keys d.s.g.block).length=(c.keys a.s.g.block).length := by
  simp only [keyMap,List.length_map]

theorem rebate (a d:Desk F P) (ds:Nat→Option Nat) (c:Cutout) (N:Nat) :
    (observed d ds c N).length≤(c.keys a.s.g.block).length :=
  Nat.le_trans (arity _ _ _) (Nat.le_of_eq (span a d c))

variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.inPlay (m:p∈sources c) : p∈a.shelf.axes := by
  apply o.live
  simp only [sources] at m
  split at m
  · rw [List.mem_append,List.mem_reverse] at m
    exact m.elim (ForestLine.Executable.pointOn o.tree.left) (ForestLine.Executable.pointOn o.tree.right)
  rw [List.mem_cons,List.mem_append,List.mem_reverse] at m
  rcases m with rfl|l|r
  · exact start o.tree.left
  · exact ForestLine.Executable.pointOn o.tree.left l
  exact ForestLine.Executable.pointOn o.tree.right r

theorem Bundle.chord (m:p∈a.shelf.axes) :
    Recut.chord d c p ↔ Recut.chord a c p := by
  unfold Recut.chord Book.activeKey
  rw [keyMap,keyMap,List.mem_map,List.mem_map]
  exact ⟨fun ⟨l,n,eq⟩=>⟨l,n,(o.view.same (o.inPlay n) m).mp eq⟩,
    fun ⟨l,n,eq⟩=>⟨l,n,(o.view.same (o.inPlay n) m).mpr eq⟩⟩

theorem Bundle.leading :
    ∃l,l∈a.shelf.axes ∧ a.s.tipKey c=a.s.g.block l ∧ d.s.tipKey c=d.s.g.block l := by
  have pos:=o.tree.positive
  rw [keyMap] at pos
  unfold Book.tipKey Cutout.leader
  rw [keyMap,keyMap]
  cases h:sources c with
  | nil => simp [h] at pos
  | cons l ls => exact ⟨l,o.inPlay (by rw [h];exact List.mem_cons_self),rfl,rfl⟩

theorem Bundle.short (bd:∀i∈a.shelf.axes,i<N) (m:r∈observed d ds c N) : r<N := by
  obtain ⟨key,_,paid⟩:=List.mem_filterMap.mp m
  unfold PortChart.Exit.Sweeper.Evict.pick at paid
  split at paid
  · exact bd _ (o.view.anchors _ _ paid).1
  contradiction

theorem Bundle.routed (bd:∀i∈a.shelf.axes,i<N) (m:p∈a.shelf.axes)
    (h:ms (a.s.g.block p)=some r) (t:Recut.chord a c p) : r∈observed d ds c N := by
  have lt:=o.view.small bd m
  have small:d.s.g.block p<N:=by omega
  exact List.mem_filterMap.mpr ⟨_,List.mem_range.mpr small,
    (ite_eq_left ((o.chord m).mpr t)).trans ((o.view.tags _ m).trans h)⟩

theorem Bundle.shadow (m:p∈a.shelf.axes) :
    (d.tag c t₀ b₀).inside p=(a.tag c t₀ b₀).inside p := by
  change decide (p≠t₀ ∧ p≠b₀ ∧ d.s.g.block p∈c.keys d.s.g.block)=
    decide (p≠t₀ ∧ p≠b₀ ∧ a.s.g.block p∈c.keys a.s.g.block)
  have h:=o.chord m
  unfold Recut.chord Book.activeKey at h
  simp only [h]


theorem Bundle.projected (mi:p∈(a.clip c t₀ b₀).shelf.axes) :
    ∃l,l∈a.shelf.axes ∧ (a.clip c t₀ b₀).s.g.block p=a.s.g.block l ∧
      (d.clip c t₀ b₀).s.g.block p=d.s.g.block l ∧
      (a.s.g.block l≠a.s.tipKey c → p=l ∧ ¬Recut.chord a c p) := by
  have lead:=o.leading
  by_cases f:p=t₀ ∨ p=b₀
  · obtain ⟨l,m,h,g⟩:=lead
    exact ⟨l,m,(ite_eq_left f).trans h,(ite_eq_left f).trans g,fun e=>(e h.symm).elim⟩
  have old:p∈a.shelf.axes:=(Shelf.axisRead.mp mi).resolve_right (fun h=>f h.2)
  by_cases h:Recut.chord a c p
  · obtain ⟨l,m,v,w⟩:=lead
    exact ⟨l,m,(ite_eq_right f).trans ((ite_eq_left h).trans v),
      (ite_eq_right f).trans ((ite_eq_left ((o.chord old).mpr h)).trans w),fun e=>(e v.symm).elim⟩
  exact ⟨p,old,(ite_eq_right f).trans (ite_eq_right h),
    (ite_eq_right f).trans (ite_eq_right (mt (o.chord old).mp h)),fun _=>⟨rfl,h⟩⟩

theorem Bundle.leaderEq (m:p∈a.shelf.axes) :
    d.s.g.block p=d.s.tipKey c ↔ a.s.g.block p=a.s.tipKey c := by
  obtain ⟨l,n,g,h⟩:=o.leading
  rw [g,h];exact o.view.same m n

theorem Bundle.repeated (fr:a.shelf.Fresh (a.tag c t₀ b₀))
    (m:p∈(a.clip c t₀ b₀).shelf.axes) :
    2*(d.clip c t₀ b₀).s.g.block p∈a.shelf.axes ∧
      (a.clip c t₀ b₀).s.g.block (2*(d.clip c t₀ b₀).s.g.block p)=(a.clip c t₀ b₀).s.g.block p := by
  obtain ⟨l,h,g,w,t⟩:=o.projected m
  rw [w,g]
  have old:=o.view.active _ h
  have eq:=o.view.owns _ h
  have ne:¬(2*d.s.g.block l=t₀ ∨ 2*d.s.g.block l=b₀):=
    fun h=>h.elim (fun h=>fr.1 (h ▸ old)) (fun h=>fr.2.1 (h ▸ old))
  refine ⟨old,(ite_eq_right ne).trans ?_⟩
  rw [Cutout.fuse,eq]
  by_cases u:a.s.g.block l=a.s.tipKey c
  · rw [u,Book.tipKey,ite_eq_left o.tree.leader]
  obtain ⟨rfl,off⟩:=t u
  exact ite_eq_right off

#print axioms keyMap
#print axioms span
#print axioms rebate
#print axioms Bundle.inPlay
#print axioms Bundle.chord
#print axioms Bundle.leading
#print axioms Bundle.short
#print axioms Bundle.routed
#print axioms Bundle.shadow
#print axioms Bundle.projected
#print axioms Bundle.leaderEq
#print axioms Bundle.repeated
end PortEpoch.Physical.Recut



/-! Rebuild the sender-only interpretation immediately after genuine
fusion. The physical header remains indexed by the old representative
raw pair. No global renaming of the search forest is assumed. -/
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


open ForestLine.Executable.Desk (Response)
open PortOwnerView (reshape)
variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.same (m:p∈(a.clip c t₀ b₀).shelf.axes)
    (n:q∈(a.clip c t₀ b₀).shelf.axes)
    (e:(a.clip c t₀ b₀).s.g.block p=(a.clip c t₀ b₀).s.g.block q) :
    (d.clip c t₀ b₀).s.g.block p=(d.clip c t₀ b₀).s.g.block q := by
  obtain ⟨x,h,A,D,_⟩:=o.projected m
  obtain ⟨z,l,E,G,_⟩:=o.projected n
  rw [A,E] at e
  exact D.trans ((o.view.together _ h _ l e).trans G.symm)

theorem Bundle.links (fr:a.shelf.Fresh (a.tag c t₀ b₀))
    (m:p∈(a.clip c t₀ b₀).shelf.axes) (si:(a.clip c t₀ b₀).s.g.role p=.plus) :
    (d.clip c t₀ b₀).s.prev ((d.clip c t₀ b₀).s.g.block p)=
      (a.clip c t₀ b₀).s.prev ((a.clip c t₀ b₀).s.g.block p) ∧
    (d.clip c t₀ b₀).s.gate ((d.clip c t₀ b₀).s.g.block p)=
      (a.clip c t₀ b₀).s.gate ((a.clip c t₀ b₀).s.g.block p) := by
  obtain ⟨l,h,g,w,t⟩:=o.projected m
  rw [g,w]
  by_cases u:a.s.g.block l=a.s.tipKey c
  · simp only [Desk.clip,Book.fold,ite_eq_left u,ite_eq_left ((o.leaderEq h).mpr u),o.before,and_self]
  obtain ⟨rfl,off⟩:=t u
  have ne:¬(p=t₀ ∨ p=b₀):=fun z=>z.elim (fun e=>fr.1 (e ▸ h)) (fun e=>fr.2.1 (e ▸ h))
  have active:¬a.s.activeKey c (a.s.g.block p):=off
  simp only [Desk.clip,Book.fold,ite_eq_right ne,ite_eq_right active] at si
  simp only [Desk.clip,Book.fold,ite_eq_right u,ite_eq_right (mt (o.leaderEq h).mp u),
    o.view.prev p h si,o.view.gate p h si,and_self]

theorem Bundle.marked (m:p∈(a.clip c t₀ b₀).shelf.axes) :
    Response.fuse.next d c b₀ ds ((d.clip c t₀ b₀).s.g.block p)=
      Response.fuse.next a c b₀ ms ((a.clip c t₀ b₀).s.g.block p) := by
  obtain ⟨l,h,g,w,t⟩:=o.projected m
  rw [g,w]
  by_cases u:a.s.g.block l=a.s.tipKey c
  · simp only [Response.next,ite_eq_left u,ite_eq_left ((o.leaderEq h).mpr u),o.before]
  obtain ⟨rfl,off⟩:=t u
  have h₀:¬a.s.activeKey c (a.s.g.block p):=off
  have h₁:¬d.s.activeKey c (d.s.g.block p):=mt (o.chord h).mp off
  simp only [Response.next,ite_eq_right u,ite_eq_right (mt (o.leaderEq h).mp u),ite_eq_right h₀,
    ite_eq_right h₁,o.view.tags p h]

theorem Bundle.anchored (fr:a.shelf.Fresh (a.tag c t₀ b₀))
    (tag:Response.fuse.next d c b₀ ds p=some q) :
    q∈(a.clip c t₀ b₀).shelf.axes ∧ (d.clip c t₀ b₀).s.g.block q=p := by
  simp only [Response.next,o.before] at tag
  split at tag
  · rename_i e
    subst p
    cases z:a.s.before c with
    | none => simp [z] at tag
    | some r =>
      simp only [z,Option.map_some,Option.some.injEq] at tag
      subst q
      have live:(a.tag c t₀ b₀).stem≠none:=by change a.s.before c≠none;rw [z];simp
      exact ⟨Shelf.axisRead.mpr (.inr ⟨live,.inr rfl⟩),
        by simp [Desk.clip,Book.fold]⟩
  split at tag
  · contradiction
  rename_i off
  obtain ⟨h,v⟩:=o.view.anchors _ _ tag
  have ne:¬(q=t₀ ∨ q=b₀):=fun z=>z.elim (fun e=>fr.1 (e ▸ h)) (fun e=>fr.2.1 (e ▸ h))
  have active:p∉c.keys d.s.g.block:=off
  refine ⟨Shelf.axisRead.mpr (.inl h),?_⟩
  simp only [Desk.clip,Book.fold,ite_eq_right ne,Cutout.fuse,v,ite_eq_right active]

theorem Bundle.awake (fr:a.shelf.Fresh (a.tag c t₀ b₀)) :
    AwakeView (a.clip c t₀ b₀) (reshape (a.clip c t₀ b₀) (d.clip c t₀ b₀))
      (Response.fuse.next a c b₀ ms) (Response.fuse.next d c b₀ ds) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ m=>Shelf.axisRead.mpr (.inl (o.repeated fr m).1),
    fun _ m=>(o.repeated fr m).2,fun _ m _ n e=>o.same m n e,
    fun _ m h=>(o.links fr m h).1,fun _ m h=>(o.links fr m h).2,fun _ m=>o.marked m,
    fun _ _ h=>o.anchored fr h⟩

#print axioms Bundle.same
#print axioms Bundle.links
#print axioms Bundle.marked
#print axioms Bundle.anchored
#print axioms Bundle.awake
end PortEpoch.Physical.Recut
