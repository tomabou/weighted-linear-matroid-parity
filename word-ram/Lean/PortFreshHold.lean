import PortFreshDesk
import PortRosterTransaction

/-! The phase queue survives all class updates, store operations
(including automatic reinstalls), and a complete pivot transaction.
Conversely, queue setup and consumption preserve the caller's chart. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}



open BoardCalendar (Log)
open PortRosterTransaction (Resident Returned)
open StencilStartup (directory)
variable {e : PortLedger.Record} {s : Log F P}

theorem Loaded.roster (h : Loaded t u e s x xs) (fr : PortRoster.Frame t u x y) :
    Loaded t u e s y xs := by
  have b := before t u
  have c := PortRoster.bounds t u
  have k : archive t u.n+5<queueBase t u := by unfold queueBase flags;omega
  have hi : extent t u+64*u.n=base t u := rfl
  refine ⟨⟨fr.layout h.space.toLayout,?_,?_,h.space.even,h.space.legal⟩,h.stored.keep ?_,h.stock⟩
  · exact (fr.same _ (by omega) (by omega) (by omega)).trans h.space.rank
  · rw [fr.same _ (by omega) (by omega) (by omega)]
    exact h.space.high
  intro i lo _
  exact fr.same _ (by omega) (by omega) (by omega)

theorem Loaded.relinked (h : Loaded t u e s x xs)
    (fr : StencilRelink.Frame t (64*u.n) (directory t u.n) (tape x) (tape y))
    (dim : y.index (header t)=64*u.n) : Loaded t u e s y xs := by
  have b := before t u
  have c := (PortRoster.regions t u).terminal
  unfold StencilPivotCursor.key at c
  have a := h.space.high
  have f := h.space.room
  have u0 : base t u=extent t u+64*u.n := rfl
  have g : x.index (header t+1)≤y.index (header t+1) := fr.base
  refine ⟨⟨⟨dim,?_,h.space.small,Nat.le_trans f g⟩,?_,Nat.le_trans a g,h.space.even,h.space.legal⟩,
    h.stored.keep ?_,h.stock⟩
  · exact (fr.free _ (by omega) (by change _<x.index _;omega)).trans h.space.pairs
  · exact (fr.free _ (by omega) (by change _<x.index _;omega)).trans h.space.rank
  intro i lo hi
  exact fr.free _ (by omega) (Nat.lt_of_lt_of_le hi a)

variable [Field F] [DecidableEq F]
    {Q : ParityInit.Table Nat F} {v : PortPrefix.Book F P}
    {S : Labels} {w : FiveStore.Store F} {pairs : StencilPivotQueue.Pairs} {resume : Nat}

theorem Loaded.returned (h : Loaded t u e s x xs)
    (out : Returned t u d S Q v w x r R C pairs resume y) : Loaded t u e s y xs := by
  obtain ⟨a,Q',fr,st,b⟩ := out.actual
  have q := h.roster fr
  refine ⟨⟨b.layout,b.state.chart.banks.manifest.rank,Nat.le_trans q.space.high st.output.base,
    h.space.even,h.space.legal⟩,h.stored.keep ?_,h.stock⟩
  exact fun i l f=>out.fixed i l (Nat.lt_of_lt_of_le f h.space.high)

theorem Frame.resident (f : Frame t u x y) (lay : Space t u x)
    (h : Resident t u d S Q v w x r) : Resident t u d S Q v w y r := by
  have a := h.state
  have b := f.space lay
  exact ⟨⟨⟨⟨f.tracks a.chart.banks.tracked,f.manifest a.chart.banks.manifest,
    Nat.le_trans (Nat.le_add_right _ _) b.room⟩,f.buffer lay a.chart.buffer,a.chart.image⟩,
    a.safe,a.old,f.res.trans a.empty⟩,b.toLayout,f.encoded h.data,h.all⟩

#print axioms Loaded.roster
#print axioms Loaded.relinked
#print axioms Loaded.returned
#print axioms Frame.resident
end PortFreshBank
