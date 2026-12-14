import PortEpochAwakeJournal
import PortEpochCleanFree
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean.Dawn
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


open PortGauge.Deck (key span)
open PortFreshBank (Space)
open PortGauge.Reroll (dimensions)

open PortGauge.Trim.Yard (under endBox fence)
open PortGauge.Trim.Yard.Files (mirror)
open PortSeat (Locked depot table handle)
variable {ms : Nat→Option Nat} {s₂ : FiveStore.Store F}

open PortEpoch.Later (Live)
open PortChart.Exit.RoundState (countAxes)
open PortChart.Exit.Chronicle (reset launch nd_map)
open PortBill (lines)
open PortFreshPairs (queue)
open PortFreshBank (Loaded Meter)
open PortBufferStart (blank)
open PortWalkPath (Prepared)
open PortChart.Exit.SignedSweep (Flags)
open PortBatchArchive (Banks)
open PortPivot (Bid)
open FiveStore (initial eval)
variable {bid : Bid} {labels₀ : Labels} {v : PortPrefix.Book F P} {label : Nat→Nat} {ev : PortLedger.Record}


open PortClipVacant (Pair)
open StencilClipSpec (fresh)
open PortGauge.Trim.Yard.Ink (Dormant)
variable {g₀ : PortEpoch.Later.Awake t sc u v x}

theorem setup (g : PortEpoch.Later.Awake t sc u v x)
    (a₀ : PortChart.Exit.Chronicle.Active u g.X.line g.X.book ev label) :
    PortLedger.Valid (lines u.m u.n) (massBook u ev) ∧
      g.X.line.desk.shelf.axes.length≤2*lines u.m u.n+
        2*(PortLedger.cuts (massBook u ev).start).length := by
  have p:=a₀.hist.place
  have h:=launch (s:=g.X.line) p a₀.hist.valid.final
  have n:=g.ready.state.mounted.st.escrow.unique
  have sub : g.X.book.cs.map label ⊆PortLedger.cuts ev.last := by
    intro i m;exact (p.reach i).mpr (List.mem_map.mp m)
  have y:=PortLedger.placed ⟨nd_map n p.inj,sub⟩
  rw [List.length_map] at y
  rw [←PortEpoch.dimension u]
  refine ⟨h.hist.valid,?_⟩
  change _≤2*grand u+2*(PortLedger.cuts ev.last).length
  rw [countAxes g.ready.state.mounted.st g.ready.state.even];omega

def matrix (g : PortEpoch.Later.Awake t sc u v x) :=
  mat g.s (physical u.n) g.X.line.desk.shelf.axes

def pool (g : PortEpoch.Later.Awake t sc u v x) :=
  queue (physical u.n) (lines u.m u.n) g.X.line.desk.shelf.axes

theorem loaded (g : PortEpoch.Later.Awake t sc u v x) (a₀ : PortChart.Exit.Chronicle.Active u g.X.line g.X.book ev label)
    (v₁ : Valid t u g.R y (initial (matrix g)) g.r g.X.book g.d g.ds g.num g.past) :
    ∃z,Runs sc u (PortFreshBank.program t) y z (70*physical u.n+37) ∧
      PortFreshBank.Frame t u y z ∧
      PortFreshBank.Loaded t u (massBook u ev) (BoardCalendar.init g.X.line.desk) z (pool g) := by
  obtain ⟨ok,size⟩:=setup g a₀
  have l:=v₁.plan.sides
  rw [g.view.shelf] at l
  exact PortFreshBank.load sc v₁.plan.space l v₁.plan.encoded ok size
    (fun _ m=>g.axes m) rfl

theorem prepared (g : PortEpoch.Later.Awake t sc u v x) (a₀ : PortChart.Exit.Chronicle.Active u g.X.line g.X.book ev label)
    (c : Moved t u x y) (w : PortFreshBank.Frame t u y z)
    (h : PortFreshBank.Loaded t u (massBook u ev) (BoardCalendar.init g.X.line.desk) z (pool g))
    (file : Valid t u g.R z (initial (matrix g)) g.r g.X.book g.d g.ds g.num g.past)
    (empty : x.result=[]) :
    Prepared t u g.bid (initialLabels u g.X.line.desk.shelf.B)
      (blank (P:=P) (matrix g)) (initial (matrix g)) z g.r
      (BoardCalendar.init g.X.line.desk) (pool g) (massBook u ev) := by
  have l:=file.plan.sides
  rw [g.view.shelf] at l
  refine ⟨⟨c.banks w g.flags,file.live,rfl,w.res.trans (c.result.trans empty),h.space.toLayout,
    file.plan.encoded,l⟩,h,Meter.launch _ (setup g a₀).2 (List.length_take_le _ _),?_⟩
  intro i m j n
  have lo : i∈g.X.line.desk.shelf.axes:=List.mem_append.mpr (.inl m)
  have hi : j∈g.X.line.desk.shelf.axes:=List.mem_append.mpr (.inr n)
  rw [FiveStore.initial_exact]
  exact ((keep (s:=g.s) lo hi (g.axes lo) (g.axes hi)).trans (g.old.1 i m j n).symm).symm

theorem free (g : PortEpoch.Later.Awake t sc u v x)
    (h : g.X.line.desk.meet=some (i,j))
    (d : g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j) :
    PortTwin.Vacant (eval (initial (matrix g))) (g.current.tag i j).board.newGates := by
  let H:=g.current.tag i j
  have ok:= (g.current.diary.restart g.current.present g.current.roots g.current.folios h d).contact
  have low (l : Nat) (hi : g.X.line.desk.vacant≤l) : l∉g.X.line.desk.shelf.axes :=
    fun m=> Nat.not_lt_of_le hi (Desk.spareGt m)
  rw [FiveStore.initial_exact]
  intro p b
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp b
  obtain ⟨_,_,_,_,a,c⟩:=PortTwin.Masks.fresh ok m
  change Pair (g.X.line.desk.vacant+k) (H.board.active k).row at a
  change Pair (g.X.line.desk.vacant+k) (H.board.active k).col at c
  unfold Pair at a c
  exact ⟨fun _=>away (.inl (low (H.board.active k).col (by omega))),
    fun _=>away (.inr (low (H.board.active k).row (by omega)))⟩


#print axioms prepared
#print axioms loaded
#print axioms free
end Clean.Dawn
end PortEpoch.Physical.Reader

