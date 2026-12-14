import PortFreshLine

/-! The two reversed-child branches and an ordinary discovery leave the
whole free queue unchanged. The unused dummy arguments in the reference
command are eliminated by the route discriminator itself. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P]


open ForestLine.Executable (Frontline Desk)
open BoardCalendar (Log History)
open PortFreshPairs (demand)
open PortLedger (Valid Record)
variable {z₀ z₁ : Record} {s q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Loaded.rise (h : Loaded t u z₀ s x xs)
    (sync : s.desk=f.desk) (a : f.Armed sc A rs E) (m : f.desk.meet=none)
    (p : f.desk.discover=some (i,j)) :
    Move t u z₀ sc A rs E s (s.wake (f.pool j) i j) f (f.rising i j) x xs := by
  obtain ⟨live,progress⟩ := a.rose m p
  have l : s.desk.LiveState sc := sync.symm ▸ a.ready.live
  have e : s.desk.Discovery i j := by
    rw [sync]
    obtain ⟨_,send,idle,tight,edge⟩ := a.ready.live.discovered p
    exact ⟨send,idle,edge,tight⟩
  exact ⟨by change s.desk.wake _ _ _=f.desk.wake _ _ _;rw [sync],live,
    .wake _ l e,progress,h.space,h.stored,h.stock.toReady.wake _ _ _,h.stock.account⟩

private theorem joinOne (a : f.Armed sc A rs E) (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j) :
    (f.joining i j).Armed sc A rs E ∧ (f.joining i j).desk.stock<f.desk.stock := by
  have fresh := f.desk.fresh (f.desk.indexedFork i j)
  exact ⟨a.fuseAt m p fresh,(a.ready.fuseAt m p fresh).2.2.2⟩

theorem Loaded.scrub {l b : Nat} (h : Loaded t u z₀ s x xs)
    (sync : s.desk=f.desk) (a : f.Armed sc A rs E) (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.scrub l b) :
    Move t u z₀ sc A rs E s (s.scrub l b) f (f.joining i j) x xs := by
  have w := joinOne a m p
  refine ⟨?_,w.1,Log.scrubbed,w.2,h.space,h.stored,h.stock.toReady.scrub _ _,h.stock.account⟩
  change s.desk.scrub l b =
    (f.desk.route f.mark (f.desk.indexedFork i j)).apply f.desk (f.desk.indexedFork i j)
      f.desk.vacant (f.desk.vacant+1)
  rw [sync,dir]
  rfl

theorem Loaded.swing {l b : Nat} (h : Loaded t u z₀ s x xs)
    (sync : s.desk=f.desk) (a : f.Armed sc A rs E) (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.swing l b)
    (rev : s.finalStage l=false) :
    Move t u z₀ sc A rs E s (s.swing l b) f (f.joining i j) x xs := by
  have w := joinOne a m p
  have turn : s.desk.s.Turning sc l b := by
    rw [sync]
    have r := a.ready.live.routed a.ready.active m (a.ready.live.forkRead m p)
    rw [dir] at r
    cases r with
    | swing q _ _ => exact q
  refine ⟨?_,w.1,Log.swung turn rev,w.2,h.space,h.stored,h.stock.toReady.swing _ _,h.stock.account⟩
  change s.desk.swing l b =
    (f.desk.route f.mark (f.desk.indexedFork i j)).apply f.desk (f.desk.indexedFork i j)
      f.desk.vacant (f.desk.vacant+1)
  rw [sync,dir]
  rfl

#print axioms Loaded.rise
#print axioms Loaded.scrub
#print axioms Loaded.swing
end PortFreshBank
