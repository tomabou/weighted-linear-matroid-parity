import PortCopyShows
/-! Reconstruct the authoritative post-copy state by executing the roster
pass on the same cards, with no external label assignment or guessed
balance or empty-queue assumption. -/
namespace PortCopyRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortTwin (Card cards)
open PortRoster (Roster Shows Encoded Layout bounds regions)
open PortRoster.Roles (Wide Notice Args Growth)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open TensorBlocks (Table)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {r : Roster} {R C : List Nat}



variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

open PortCopyLedger (assign)
open PortPrefix (Book)
open PortRawPath (Resident)
open PortPivot (Bid)
open PortGauge.Deck (Gap Guard Saved key)
open StencilPort (header)
open PortTwin (Output InputState)
open FiveStore (Store)
variable {b : Bid} {S : Labels} {v : Book F P} {s s₂ : Store F}


structure Window (t : Table) (u : Input F P) (M A J : Nat) (x : Ctrl F P)
    (ps : List (Gate Nat)) : Prop where
  low : queueBase t u≤M
  high : M+physical u.n≤positions t u
  start : extent t u+physical u.n≤J
  stop : J+7*ps.length<A
  sentinel : x.index (J+7*ps.length)=J

theorem inside (g : Window t u M A J x ps) (out : Output t u s s₂ M A J x y a m ps j)
    (old : Resident t u b S R C v s x r) :
    Resident t u b S R C (assign v s a m ps j) s₂ y r := by
  have mask := g.low
  have high := g.high
  have lo := g.start
  have hi := g.stop
  have limit := (regions t u).labels
  have q:= (regions t u).flags
  have offset : key t u.n+2=archive t u.n := (regions t u).terminal
  have endAt : flags t u.n=archive t u.n+6 := rfl
  have room:=Nat.le_trans old.layout.room out.guard.alloc
  have shown : Manifest t u b y := old.banks.manifest.move
    (fun _ l h=>out.guard.keep _ (by omega) (by omega) (.inl (by omega)))
  refine ⟨⟨old.banks.tracked.move ?_ ?_,shown,by omega⟩,out.cursor.live,
    PortCopyLedger.linked old.old out,out.guard.result.trans old.empty,
    ⟨out.cursor.live.live.dim,shown.pairs,old.layout.small,room⟩,?_,old.all⟩
  · intro i m
    exact out.guard.keep _ (by omega) (by omega) (.inl (by omega))
  · intro i m
    exact out.guard.keep _ (by omega) (by omega) (.inr (by omega))
  intro i m
  rw [out.guard.keep _ (by omega) (by unfold physical at lo;omega) (.inr (by omega))]
  exact old.data i m

theorem retain (h : Resident t u b S R C v s x r) (w : Wide t u x y)
    (bits : Encoded t u (replay r ps) y) (nd : Separate R C ps) :
    Resident t u b S (R++ps.map Gate.col) (C++ps.map Gate.row) v s y (replay r ps) := by
  have layout:=w.layout h.layout
  exact ⟨⟨w.tracks h.banks.tracked,w.manifest h.banks.manifest,
    Nat.le_trans (Nat.le_add_right _ _) layout.room⟩,w.buffer h.layout h.buffer,
    h.old,w.res.trans h.empty,layout,bits,shows h.all nd⟩

theorem install (sc : Scalars P) (old : Resident t u b S R C v s x r)
    (site : InputState t u s M A J x a m ps)
    (win : Window t u M A J x ps) (out : Output t u s s₂ M A J x y a m ps j)
    (nd : Separate R C ps) :
    ∃ z, Runs sc u (mark t) y z (fee (physical u.n) ps.length) ∧ Wide t u y z ∧
      Resident t u b S (R++ps.map Gate.col) (C++ps.map Gate.row)
        (assign v s a m ps j) s₂ z (replay r ps) ∧
      Saved t u z (J+7*ps.length) (J+7*ps.length) := by
  have a₁ := inside win out old
  have low:=site.gap.lo
  have start:=win.start
  have q:=win.high
  have endAt:=win.stop
  have loc:=(regions t u).labels
  have free:=out.guard.keep (J+7*ps.length) (by omega) endAt (.inr (by omega))
  obtain ⟨z,run,w,data⟩ := markRun sc a₁.layout a₁.data
    (project (site.deck.move (out.guard.still site.gap))) start out.cursor.anchor.cursor
    (free.trans win.sentinel)
  have big:=PortGauge.Deck.floor t u.n
  exact ⟨z,run,w,retain a₁ w data nd,
    (w.keep _ (by omega) (.inl (by have:=site.gap.hi;omega))).trans out.cursor.saved.cursor,
    (w.keep _ (by omega) (.inl (by have:=site.gap.hi;omega))).trans out.cursor.saved.stop⟩

#print axioms inside
#print axioms install
end PortCopyRoster
