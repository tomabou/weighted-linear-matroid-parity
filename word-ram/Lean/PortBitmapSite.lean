import PortTransaction
import PortBitmapLead

/-!
Physical entry from two marked slot vectors. N, the count and both payload
pointers are recovered from the stored header. The bitmap can be compacted
in place: it shares the subsequent solver's active-label workspace. The
stored membership flags and slot directory are outside this aperture.
-/
namespace PortBitmapSite
open Lean.Grind PortBill PortPrefix PortDispatchLedger
open PortTransaction (entry)
open PortChart (Labels queueBase positions extent archive flags)
open PortPivot (Bid)
open PortPivotBook (held)
open PortBatchArchive (Banks)
open PortChart.Replay (cmd)
open PortController (step)
open PortBitmap (order Marked)
open PortStencilNext (addr)
open StencilPivotCursor (key)
open StencilPivotQueue (Pairs)
open StencilRelink (Buffer)
open StencilStartup (directory)
open StencilPort (header)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store eval)
open FiveBound (width)
open ParityPriceDigits (count)
open ParityCode ParityRectRun

variable {k ret resume reject : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back anchor more : Program}

def ready (a : Recipe .rect (2*k) (4*k+1)) (anchor : Program) (resume : Nat) :=
  PortBitmapLead.front a.tab (entry a anchor resume)

structure Linked (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (anchor more : Program) : Prop where
  solver : PortPeelRoute.Site a ret front back reject (addr anchor) (ready a anchor resume) more
  replay : PortReplayAt.Installed (body a ret front back) (cmd a.tab) anchor resume

theorem link (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let anchor := PortPeelSite.pre a ret front gap onset
  let suffix := (cmd a.tab).emit (addr anchor) ++ [Inst.jump resume] ++
    StencilCode.emit (PortBitmapCompact.cmd a.tab) (addr (entry a anchor resume))
  have eq : PortPeelSite.pre a ret front gap (onset++suffix)=ready a anchor resume := by
    simp only [ready,entry,PortBitmapLead.front,PortReplayAt.place,anchor,suffix,PortPeelSite.pre,
      PortChart.commit,List.append_assoc]
    rfl
  obtain ⟨tail,pos⟩ := PortPeelSite.together a ret front gap (onset++suffix)
    reject (addr anchor) more
  rw [eq] at pos
  refine ⟨tail,pos,?_⟩
  rw [pos]
  unfold PortReplayAt.Installed
  simp only [PortPivotLoop.body,PortPivotProducer.body,PortPivotProducer.front,
    PortPivotGate.pre,PortPivotGate.screen,PortPivotGate.testAt,PortPivotGuard.extend,
    PortPivotGuard.test,PortDispatchLedger.body,PortStencilPortal.wrap,
    PortPeelLead.front,ready,PortBitmapLead.front,List.append_assoc]
  exact ⟨_,rfl⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {v : Book F P} {s : Store F} {xs : Pairs} {rows cols : List Nat} {f : Nat → Nat}
    {x y : Tape F} {ctrl out : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid}

structure Active (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (d : Bid) (L : Labels)
    (v : Book F P) (s : Store F) (rows cols : List Nat) (f : Nat → Nat)
    (ctrl : Ctrl F P) (x : Tape F) (pc : Nat) : Prop where
  banks : Banks a.tab u d L (pack ctrl x pc)
  buffer : Buffer a.tab s (physical u.n) (width u.n) (directory a.tab u.n) x
  marked : Marked (physical u.n) (queueBase a.tab u) rows cols x
  old : held u.n v s
  live : PortLedger.UniqueIn (rows++cols) (List.range (physical u.n))
  unique : ParityNonzero.Only (eval s) rows cols f

def Prepared (a : Recipe .rect (2*k) (4*k+1)) (s : Store F)
    (u : Input F P) (rows cols : List Nat) (x y : Tape F) :=
  PortBitmapCompact.Output a.tab s (physical u.n) (width u.n) (directory a.tab u.n)
    (queueBase a.tab u) rows cols x y

omit [IntModule P] [LE P] [DecidableLE P] in
theorem transfer (pre : Prepared a s u rows cols x y)
    (r : PortReplayRun.Result a.tab u d L v s xs ctrl resume y out) :
    PortReplayRun.Result a.tab u d L v s xs ctrl resume x out := by
  have mem := pre.guard
  refine ⟨r.banks,r.buffer,r.dense,r.stored,r.ordered,r.growth,
    Nat.le_trans mem.base r.base,?_,?_,r.value,r.result,r.pc⟩
  · intro i lo hi
    have k := PortChart.archiveDir a.tab u.n
    unfold extent positions queueBase flags at lo
    exact (r.caller _ lo (Nat.lt_of_lt_of_le hi mem.base)).trans
      (mem.fixed _ (by unfold key physical;omega) hi (.inr (by unfold queueBase flags physical;omega)))
  intro i lo hi
  exact (r.field _ lo (Nat.lt_of_lt_of_le hi mem.base)).trans (mem.field _ lo hi)

theorem launch (legal : u.Legal) (sc : Scalars P)
    (site : Linked a ret front back reject resume anchor more)
    (input : Active a u d L v s rows cols f ctrl x (addr (entry a anchor resume))) :
    ∃ y j, Segment (step (body a ret front back) sc u)
        (pack ctrl x (addr (entry a anchor resume))) (pack ctrl y (addr (ready a anchor resume))) j ∧
      j≤64*(physical u.n*width u.n) ∧ Prepared a s u rows cols x y ∧
      PortPeelRoute.Active a u d L v s (order (physical u.n) rows)
        (order (physical u.n) cols) f ctrl y (ready a anchor resume) := by
  have ptr : key (directory a.tab u.n) (physical u.n)+2=archive a.tab u.n :=
    (PortChart.archiveDir _ _).symm
  have atCount : x.ix (key (directory a.tab u.n) (physical u.n)+3)=count u := by
    rw [show (3:Nat)=2+1 by rfl,←Nat.add_assoc,ptr]
    exact input.banks.manifest.pairs
  have limit : count u≤physical u.n := by
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  have pos : queueBase a.tab u=key (directory a.tab u.n) (physical u.n)+8+count u := by
    unfold queueBase flags;omega
  have room : queueBase a.tab u+2*physical u.n≤x.ix (header a.tab+1) :=
    Nat.le_trans (Nat.le_add_right _ _) input.banks.room
  obtain ⟨y,j,g,e,o⟩ := PortBitmapLead.run a reject (addr anchor) sc u ctrl (entry a anchor resume)
    more input.buffer atCount limit pos room input.marked
  have cap : j≤64*(physical u.n*width u.n) := by
    have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have positive : 0<physical u.n := Nat.mul_pos (by decide : 0<64) hn
    have high := Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos hn)
    unfold PortBitmapCompact.fee at e
    omega
  have small : PeelArray.bound (physical u.n) (rows++cols) :=
    fun _ hi => List.mem_range.mp (input.live.2 hi)
  have live : PortLedger.UniqueIn (order (physical u.n) rows ++ order (physical u.n) cols)
      (List.range (physical u.n)) :=
    ⟨PortBitmap.distinct input.live.1 small,
      fun _ hi => List.mem_range.mpr (PortBitmap.boundBoth _ _ _ _ hi)⟩
  rw [site.solver]
  exact ⟨y,j,g,cap,o,input.banks.hold o.guard,o.buffer,o.input,input.old,live,
    PortBitmap.unique input.live.1 small input.unique⟩

#print axioms link
#print axioms transfer
#print axioms launch
end PortBitmapSite
