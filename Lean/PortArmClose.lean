import PortArmPre
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Discharging the actual old owner list after contraction gives
a fully typed store on the new axes, not merely its numeric matrix.
Both the size and the liveness of *all* actual release addresses are
derived from the old chart, not asserted by an external event. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}


variable {old : Store F} {m : Nat}

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Collision.addresses (h : Collision t u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (net : Network u f.desk f.mark w) : ∀ p∈released u f i j,p<physical u.n := by
  have hi := h.start.loaded.stock.high
  rw [h.session.desk] at hi
  exact fun _ g=>PortChart.Exit.Sweeper.Evict.live net hi g

omit [DecidableLE P] in
theorem Collision.owned (h : Collision t u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (arms : ReadyArms u R x q f i j)
    (own : PortOwnership.Owned old (Stable f.desk f.mark))
    (trace : Trace (width u.n) old (released u f i j) post γ) :
    let next := f.fuseAt i j (2*k) (2*k+1)
    PortOwnership.Owned post (Stable next.desk next.mark) ∧ eval post=eval old ∧
      γ*width u.n+FiveStore.width post≤FiveStore.width old+2*(released u f i j).length := by
  have high := h.start.loaded.stock.high
  have dir := arms.directory.slots.bounded
  have ready := h.start.loaded.stock.toReady
  have fresh := (ready.fresh (f.desk.indexedFork i j)).1
  have l : q.desk.LiveState sc := by rw [h.session.desk];exact h.session.armed.ready.live
  have free := ready.plan l
  rw [h.session.desk] at free fresh dir high
  have v := h.session.armed.ready.live
  have plan := v.book.plan (b:=v.family) rfl rfl (v.forkRead h.meet h.root) free
  have done := observed fresh plan own (fun _ g=>dir _ (high _ g)) trace
  let c := f.desk.indexedFork i j
  change PortOwnership.Owned post
    (Stable ((f.desk.route f.mark c).apply f.desk c (2*k) (2*k+1))
      ((f.desk.route f.mark c).next f.desk c (2*k+1) f.mark)) ∧ _
  unfold c
  rw [h.dir];exact done

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem After.complete (h : After t u d S v post x y r q k ys z₁ sc A rs E f i j)
    (own : let g := f.fuseAt i j (2*k) (2*k+1)
      PortOwnership.Owned post (Stable g.desk g.mark)) :
    Complete (f.fuseAt i j (2*k) (2*k+1)) post := by
  have m := h.prepared.matrix
  rw [h.session.desk] at m
  have h' := PortChart.Exit.Sweeper.Evict.split own
  exact ⟨⟨m,h'.2⟩,h'.1⟩

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem After.shifted (h : After t u d S v s x y r q k ys z₁ sc A rs E f i j)
    (ar : Arena t u R x) (o : Owners u R x (step q f i j k))
    (tag : Tags u R x (f.fuseAt i j (2*k) (2*k+1))) (ds : Shipment u R x f i j) :
    Owners u R y (step q f i j k) ∧ Tags u R y (f.fuseAt i j (2*k) (2*k+1)) ∧
      Shipment u R y f i j := by
  have same := h.guard.stays ar
  have hn := Nat.lt_of_lt_of_le h.prepared.resident.buffer.live.positive
    h.prepared.resident.buffer.live.narrow
  have := location u.n R
  refine ⟨o.stays same,?_,ds.copy ?_⟩
  · intro j g
    exact (same _ (by unfold PortArm.Donor.bank;omega)
      (by unfold PortArm.Donor.bank;omega)).trans (tag j g)
  intro i a b
  unfold PortArm.Donor.head at a
  unfold PortArm.Donor.last at b
  exact same _ (by omega) (by omega)

#print axioms Collision.addresses
#print axioms Collision.owned
#print axioms After.complete
#print axioms After.shifted
end PortClip
