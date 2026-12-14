import PortChartGaugeControl
import PortRawPath

/-! The ordinary replay transaction retains the consumed support words and its start sentinel. Expose them in the conclusion of the very same machine run, not as an independent postulate or choice of permutation. -/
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


open PortGauge.Deck (key)
open PortChart.Replay (Changed)
variable {w : Ctrl F P} {t : Table}

structure Spool (t : Table) (u : Input F P) (w : Ctrl F P) (xs : Pairs) : Prop where
  stop : w.index (key t u.n+1)=queueBase t u+5*xs.length
  start : w.index (queueBase t u+5*xs.length)=queueBase t u+3*xs.length
  words : StencilPivotQueue.words (tape w) (queueBase t u+3*xs.length) xs
  fits : queueBase t u+5*xs.length<positions t u

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem spoolKept (h : Restored t u d L xs ctrl) (p : Changed t u ctrl w 10) :
    Spool t u w xs := by
  have a := h.ready
  have b := h.space
  have z := PortGauge.Deck.floor t u.n
  have c : flags t u.n=key t u.n+8 := by
    rw [flags,PortChart.archiveDir];rfl
  have e : key t u.n+1<positions t u := by unfold positions queueBase;omega
  exact ⟨(p.same _ (by omega) (by omega) (.inl e)).trans a.stop,
    (p.queue (by omega) b).trans a.start,
    StencilPivotQueue.copy a.data (fun _ l h=>p.queue (by omega) (by omega)),b⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem tracked (legal : u.Legal) (hc : 64≤c)
    (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (site : Installed (body a ret front back) (cmd a.tab) anchor resume)
    (h : After a.tab u d L v s xs ctrl (PortChart.addr anchor) x z) (sc : Scalars P) (deg : Nat) :
    ∃ y l, Segment (step (body a ret front back) sc u)
      (pack ctrl z (PortChart.addr anchor)) y l ∧
      l≤cost bill (PortFuel.prices u.n c deg (kernel a u.n)) ∧
      Result a.tab u d L v s xs ctrl resume x y ∧ Spool a.tab u y xs := by
  obtain ⟨y,r,change,banks⟩ := PortChart.Replay.run sc h.restored
  obtain ⟨l,e,lim⟩ := PortReplayAt.invoke site rfl r
  have cap := PortReplayBill.paid legal hc deg (kernel a u.n) good mode work
  have b := PortReplayBill.buffer (x:=pack ctrl z (PortChart.addr anchor))
    h.buffer h.restored.room change
  have spool : Spool a.tab u y xs := spoolKept h.restored change
  refine ⟨_,l,e,Nat.le_trans lim cap,⟨⟨banks.tracked,banks.manifest.move (fun _ _ _ => rfl),banks.room⟩,
    b,h.dense,h.stored,h.ordered,h.growth,?_,?_,?_,change.val,change.res,rfl⟩,⟨spool.stop,spool.start,spool.words,spool.fits⟩⟩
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

theorem closeTracked (legal : u.Legal) (hc : 64≤c)
    (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (site : Installed (body a ret front back) (cmd a.tab) anchor resume)
    (done : ∀ y, Result a.tab u d L v s xs ctrl resume x y → Spool a.tab u y xs → post y) :
    Closing a ret front back sc u d L v s xs ctrl (PortChart.addr anchor) x c deg bill post := by
  intro z h
  obtain ⟨y,l,e,cap,r,f⟩ := tracked legal hc good mode work site h sc deg
  exact ⟨y,l,e,cap,done y r f⟩


#print axioms tracked
#print axioms closeTracked
end PortReplayRun

