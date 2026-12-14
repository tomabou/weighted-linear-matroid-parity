import PortReplayAt
import PortChartReplay

/-!
At the loop's actual completion address, rewalk the emitted paired words,
update the logical side and slot of every original even endpoint, and
jump to the chosen host continuation. The entire command and jump are
paid. The returned store remains callable and agrees with the exact dense
fold of the actual exchange list. The caller supplies no post-book proof,
matching order, post-state, or runtime of the relabeling pass.
-/
namespace PortReplayRun
open Lean.Grind PortBill PortPrefix PortDispatchLedger PortBatchArchive PortPeelAttach
open PortChart (Labels tape extent positions flags queueBase archive travel)
open PortChart.Replay (cmd)
open PortPivot (Bid)
open PortPivotSeries (book store ambient Legal)
open PortPivotBook (held)
open PortRankLedger (Billed)
open PortReplayAt (Installed)
open PortController (step)
open StencilPivotQueue (Pairs)
open StencilStartup (directory)
open StencilPort (header)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open TensorBlocks (Table)
open RollKernel (Recipe)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {k c deg resume ret : Nat} {bill : Bill}
    {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {v : Book F P} {s : Store F} {xs : Pairs} {x z : Tape F}
    {ctrl : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {a : Recipe .rect (2*k) (4*k+1)}
    {front back anchor : Program} {post : Ctrl F P→Prop}

structure Result (t : Table) (u : Input F P) (d : Bid) (L : Labels) (v : Book F P)
    (s : Store F) (xs : Pairs) (ctrl : Ctrl F P) (resume : Nat) (x : Tape F)
    (y : Ctrl F P) : Prop where
  banks : Banks t u d (travel L xs) y
  buffer : Buffer t (store u.n s xs) (physical u.n) (width u.n) (directory t u.n) (tape y)
  dense : eval (store u.n s xs)=ambient (eval s) xs
  stored : held u.n (book u.n v s xs) (store u.n s xs)
  ordered : Extends v (book u.n v s xs)
  growth : size (book u.n v s xs)=size v+xs.length
  base : x.ix (header t+1)≤y.index (header t+1)
  caller : ∀ i, extent t u≤i → i<x.ix (header t+1) → y.index i=x.ix i
  field : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+1) → y.field i=x.mem i
  value : y.value=ctrl.value
  result : y.result=ctrl.result
  pc : y.pc=resume

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem run (legal : u.Legal) (hc : 64≤c)
    (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (site : Installed (body a ret front back) (cmd a.tab) anchor resume)
    (h : After a.tab u d L v s xs ctrl (PortChart.addr anchor) x z) (sc : Scalars P) (deg : Nat) :
    ∃ y l, Segment (step (body a ret front back) sc u)
      (pack ctrl z (PortChart.addr anchor)) y l ∧
      l≤cost bill (PortFuel.prices u.n c deg (kernel a u.n)) ∧
      Result a.tab u d L v s xs ctrl resume x y := by
  obtain ⟨y,r,change,banks⟩ := PortChart.Replay.run sc h.restored
  obtain ⟨l,e,lim⟩ := PortReplayAt.invoke site rfl r
  have cap := PortReplayBill.paid legal hc deg (kernel a u.n) good mode work
  have b := PortReplayBill.buffer (x:=pack ctrl z (PortChart.addr anchor))
    h.buffer h.restored.room change
  refine ⟨_,l,e,Nat.le_trans lim cap,⟨banks.tracked,banks.manifest.move (fun _ _ _ => rfl),banks.room⟩,
    b,h.dense,h.stored,h.ordered,h.growth,?_,?_,?_,change.val,change.res,rfl⟩
  · have high := StencilPivotWindow.ceiling a.tab
    have lo : header a.tab+1<flags a.tab u.n := by unfold flags archive;omega
    have hi : header a.tab+1<positions a.tab u := by unfold positions queueBase;omega
    change _≤y.index _
    rw [change.same _ (by omega) (.inl lo) (.inl hi)]
    exact h.guard.base
  · intro i lo hi
    have bound := StencilPivotWindow.ceiling a.tab
    have addr := PortChart.archiveDir a.tab u.n
    unfold extent positions queueBase flags at lo
    have f := change.same i (by unfold archive at lo;omega)
      (.inr (by unfold queueBase flags;omega))
      (.inr (by unfold extent positions queueBase flags;exact lo))
    exact f.trans (h.guard.fixed i (by unfold StencilPivotCursor.key physical;omega) hi
      (.inr (by unfold queueBase flags physical;omega)))
  intro i lo hi
  exact (congrFun change.field _).trans (h.guard.field i lo hi)

theorem closing (legal : u.Legal) (hc : 64≤c)
    (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (site : Installed (body a ret front back) (cmd a.tab) anchor resume)
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → post y) :
    Closing a ret front back sc u d L v s xs ctrl (PortChart.addr anchor) x c deg bill post := by
  intro z h
  obtain ⟨y,l,e,cap,r⟩ := run legal hc good mode work site h sc deg
  exact ⟨y,l,e,cap,done y r⟩

#print axioms run
#print axioms closing
end PortReplayRun
