import PortChartRecutKeys
import PortArmPre
import PortArmPost
import PortArmOpen
import PortClipLeg
/-! Common low-memory frame for an ordinary collision and the forced
latch. The allocator pointer and both real-column flag regions survive
the entire sequence, without requiring any vacant logical ID to equal
the next physical dequeued ID. -/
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


structure Base (t:Table) (u:Input F P) (R:Nat) (x:Ctrl F P) (s:Store F)
    (rr:Roster) (xs:List Nat) : Prop where
  buffer:Live t u s x
  arena:Arena t u R x
  space:Space t u x
  encoded:Encoded t u rr x
  stored:Stored t u x xs

structure Prefix (t:Table) (u:Input F P) (x y:Ctrl F P) : Prop where
  early:∀i,archive t u.n≤i → i<extent t u → (i<queueBase t u ∨ positions t u≤i) →
    y.index i=x.index i
  val:y.value=x.value
  res:y.result=x.result

theorem Prefix.trans (f:Prefix t u x y) (g:Prefix t u y z) : Prefix t u x z :=
  ⟨fun i l h a=>(g.early i l h a).trans (f.early i l h a),g.val.trans f.val,g.res.trans f.res⟩

theorem Prefix.mask (f:Masked t u x y) (val:y.value=x.value) : Prefix t u x y := by
  have :=PortScanArena.order t u
  exact ⟨fun _ _ _ a=>f.keep _ (by omega) (by omega) a,val,f.res⟩

theorem Prefix.change (f:PortRoster.Frame t u x y) : Prefix t u x y := by
  have :=PortFreshBank.before t u
  exact ⟨fun _ _ h a=>f.same _ (by omega) a (.inl h),f.val,f.res⟩

theorem Prefix.pop (f:PortFreshBank.Frame t u x y) : Prefix t u x y := by
  have :=PortFreshBank.before t u
  have :=PortScanArena.order t u
  exact ⟨fun _ _ _ _=>f.low _ (by omega) (by omega),f.val,f.res⟩

theorem Base.move (v:Base t u R x s rr xs) (p:Protected t u R x y) : Base t u R y s rr xs := by
  have h:=p.mask v.arena
  have :=PortScanArena.order t u
  exact ⟨p.buffer v.arena v.buffer,p.arena v.arena,
    h.space v.space ((p.strong v.arena.above).2.1.trans v.space.dim),h.encoded v.encoded,
    v.stored.keep (fun _ _ m=>h.keep _ (by omega) m (by omega))⟩

theorem Base.roster (v:Base t u R x s rr xs) {r':Roster}
    (f:PortRoster.Frame t u x y) (enc:Encoded t u r' y) : Base t u R y s r' xs := by
  have :=PortFreshBank.before t u
  have :=PortRoster.bounds t u
  have m:archive t u.n+5<queueBase t u:=by unfold queueBase flags;omega
  have hi:extent t u+64*u.n=PortFreshBank.base t u:=rfl
  refine ⟨f.buffer v.space.toLayout v.buffer,(Guard.roster f).keep v.arena,
    ⟨f.layout v.space.toLayout,?_,?_,v.space.even,v.space.legal⟩,enc,v.stored.keep ?_⟩
  · exact (f.same _ (by omega) (by omega) (by omega)).trans v.space.rank
  · rw [f.same _ (by omega) (by omega) (by omega)]
    exact v.space.high
  intro i lo _
  exact f.same _ (by omega) (by omega) (by omega)

theorem Base.popped (v:Base t u R x s rr (k::xs))
    (g:PortFreshBank.Frame t u x y) (raw:Stored t u y xs) :
    Base t u R y s rr xs :=
  ⟨g.buffer v.space v.buffer,(Guard.fresh g).keep v.arena,g.space v.space,g.encoded v.encoded,raw⟩

theorem Base.replayed (v:Base t u R x s rr xs)
    (live:Live t u s₁ y) (h:Guard t u x y)
    (same:∀i,archive t u.n≤i→i<x.index (header t+1)→y.index i=x.index i) :
    Base t u R y s₁ rr xs := by
  have := PortScanArena.order t u
  have hi:=v.space.high
  have d:y.index (header t)=physical u.n:=live.live.dim
  have q:Space t u y:=
    ⟨⟨d,(same _ (by omega) (by omega)).trans v.space.pairs,v.space.small,Nat.le_trans v.space.room h.baseOk⟩,
      (same _ (by omega) (by omega)).trans v.space.rank,Nat.le_trans v.space.high h.baseOk,
      v.space.even,v.space.legal⟩
  refine ⟨live,h.keep v.arena,q,?_,v.stored.keep ?_⟩
  · intro i l
    have :i<physical u.n:=l
    exact (same _ (by omega) (by omega)).trans (v.encoded _ l)
  intro i _ _
  exact same _ (by omega) (by omega)

theorem returnFixed (h:PortClip.Returned t u s x y) :
    ∀i,archive t u.n≤i→i<x.index (header t+1)→y.index i=x.index i := by
  have :=PortScanArena.order t u
  intro i l e
  exact h.frame.free _ (Nat.le_trans (PortScanArena.order t u).1 l) e

theorem Base.done (v:Base t u R x s rr xs) (h:PortClip.Returned t u s₁ x y) :
    Base t u R y s₁ rr xs :=
  v.replayed h.buffer (Guard.relinked h.frame) (returnFixed h)

theorem Base.prefix (v:Base t u R x s rr xs) (h:PortClip.Returned t u s₁ x y) :
    Prefix t u x y := by
  have := PortScanArena.order t u
  have hi:=v.space.high
  exact ⟨fun _ l _ _=>returnFixed h _ l (by omega),h.value,h.result⟩

theorem Base.restored (v:Base t u R x s rr xs) (h:PortArm.Donor.Restored t u s₁ x y) :
    Base t u R y s₁ rr xs ∧ Prefix t u x y := by
  have := PortScanArena.order t u
  have hi:=v.space.high
  exact ⟨v.replayed h.live h.guard h.same,
    fun _ l _ _=>h.same _ l (by omega),h.val,h.res⟩

#print axioms Prefix.trans
#print axioms Prefix.mask
#print axioms Prefix.change
#print axioms Prefix.pop
#print axioms Base.move
#print axioms Base.roster
#print axioms Base.popped
#print axioms Base.replayed
#print axioms returnFixed
#print axioms Base.done
#print axioms Base.prefix
#print axioms Base.restored
end PortEpoch.Physical.Recut
